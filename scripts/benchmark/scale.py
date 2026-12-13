"""Phase 4 internal rehearsal. Linux with systemd user services and cgroup v2."""
import argparse
import hashlib
import os
from pathlib import Path
import platform
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"accuracy"))
from inputs import database
from probes import inspect, read, write
from score import check_frontend


def digest(data):
    return hashlib.sha256(data).hexdigest()


def generate(root, count):
    """Each function has a unique coefficient table, transform and cross-TU dependency."""
    root.mkdir(parents=True)
    files = []
    (root/"ops.h").write_text("unsigned left(unsigned);\nunsigned right(unsigned);\n#define MIX left\n")
    for i in range(count):
        file = root/f"unit{i:03}.c"
        files.append(file)
        with file.open("w") as f:
            f.write('#include "ops.h"\n')
            if not i:
                f.write("unsigned left(unsigned x) { return x + 1u; }\n"
                        "unsigned right(unsigned x) { return x ^ 17u; }\n")
            for j in range(100):
                n = i*100+j
                f.write(f"unsigned transform{n}(unsigned x) {{\n    static const unsigned coeff[] = {{\n")
                for k in range(64):
                    f.write(f"        {(n*65537+k*2654435761) % 2**32}u,\n")
                f.write("    };\n")
                for k in range(16):
                    f.write(f"    x ^= coeff[(x + {k}u) & 63u];\n    x *= {2*k+3}u;\n")
                f.write("    if (x & 1u) {\n        return MIX(x);\n    }\n    return right(x);\n}\n")
    database(root, files, ["clang-18", "-std=c17"])


def measure(dest, command):
    # Called within a fresh group, so memory.peak includes transient Clang children.
    group = Path("/sys/fs/cgroup") / Path("/proc/self/cgroup").read_text().strip().split("::")[1].lstrip("/")
    start = time.monotonic()
    with (dest/"cli.log").open("w") as log:
        proc = subprocess.run(command, stdout=log, stderr=subprocess.STDOUT)
    write(dest/"resources.json", dict(seconds=time.monotonic()-start,
          peak_bytes=int((group/"memory.peak").read_text()), exit=proc.returncode,
          events=(group/"memory.events").read_text()))


def invoke(opts, root, folder, cache, mode="precise"):
    folder.mkdir(parents=True)
    command = [opts.cli, root, "--compile-commands", root/"compile_commands.json",
               "--extractor", opts.extractor, "--profile", "misra", "--accuracy", mode,
               "--cache", cache, "--out", folder]
    runner = ["systemd-run", "--user", "--pipe", "--wait", "--collect",
              "-p", "MemoryAccounting=yes", "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0",
              "-p", "RuntimeMaxSec=1800", "--setenv=RAYON_NUM_THREADS=4",
              "--setenv=CPG_STRICT_CLANG=1", "--setenv=PATH="+os.environ["PATH"],
              sys.executable, "-B", Path(__file__).resolve(), "_measure", folder, *command]
    with (folder/"service.log").open("w") as log:
        proc = subprocess.run(runner, stdout=log, stderr=subprocess.STDOUT)
    if proc.returncode or not (folder/"resources.json").exists():
        raise RuntimeError("service failed: "+str(folder))
    result = read(folder/"resources.json")
    if result["exit"]:
        raise RuntimeError("CLI failed: "+str(folder))
    tus = len(read(root/"compile_commands.json"))
    check_frontend((folder/"cli.log").read_text(), tus)
    q = inspect(folder, tus, mode)
    return dict(**result, mode=mode, quality=q)


if __name__ == "__main__" and sys.argv[1:2] == ["_measure"]:
    measure(Path(sys.argv[2]), sys.argv[3:])
    sys.exit(0)


def manifest(root):
    return {f.name: dict(lines=len(f.read_bytes().splitlines()), sha256=digest(f.read_bytes()))
            for f in sorted(root.iterdir()) if f.suffix in {".c", ".h", ".cpp"}}


def machine(opts):
    return dict(host=platform.node(), kernel=platform.release(),
                cpu=next(x for x in Path("/proc/cpuinfo").read_text().splitlines()
                         if x.startswith("model name")),
                memory=Path("/proc/meminfo").read_text().splitlines()[0],
                cli=digest(opts.cli.read_bytes()), extractor=digest(opts.extractor.read_bytes()),
                threads=4, group_limit_bytes=8*1024**3)


def inventory(opts):
    root = opts.out/"src"
    generate(root, opts.units)
    pin = dict(sources=manifest(root), machine=machine(opts), database=read(root/"compile_commands.json"))
    write(opts.out/"input.json", pin)
    return root, pin


def run(opts):
    root, pin = inventory(opts)
    db = root/"compile_commands.json"
    files = pin["database"]
    lines = sum(x["lines"] for name,x in pin["sources"].items() if name.endswith(".c"))
    shared = opts.out/"cache"
    steps = ["cold1", "cold2", "cold3", "warm", "reverse", "source", "source_clean",
             "header", "header_clean"]
    for label in steps:
        if label == "reverse":
            write(db, files[::-1])
        elif label == "source":
            write(db, files)
            path = root/"unit001.c"
            path.write_text(path.read_text().replace("return right(x);", "return left(x);", 1))
        elif label == "header":
            path = root/"ops.h"
            path.write_text(path.read_text().replace("MIX left", "MIX right"))
        cache = shared if label in {"cold1", "warm", "source", "header"} else opts.out/("cache-"+label)
        folder = opts.out/label
        if machine(opts) != pin["machine"]:
            raise ValueError("machine or binary changed")
        before = manifest(root)
        result = invoke(opts, root, folder, cache)
        if manifest(root) != before or machine(opts) != pin["machine"]:
            raise ValueError("inputs changed")
        write(folder/"record.json", dict(**result, lines=lines, sources=before,
              database=read(db)))
        print(label, result["seconds"], result["peak_bytes"], result["quality"]["cache_hits"], flush=True)


def options():
    parser = argparse.ArgumentParser()
    for field in ("cli", "extractor", "out"):
        parser.add_argument("--"+field, type=lambda p: Path(p).resolve(), required=True)
    parser.add_argument("--units", type=int, default=100)
    opts = parser.parse_args()
    if opts.out.exists():
        parser.error("use a fresh output directory")
    if opts.units < 2:
        parser.error("at least two units needed")
    return opts


if __name__ == "__main__":
    run(options())

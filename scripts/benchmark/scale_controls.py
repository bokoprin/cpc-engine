"""Supplementary controls, not independent commercial certification."""
import argparse
from pathlib import Path
import shutil
import subprocess

from scale import database, digest, generate, invoke, machine, manifest, read, write
from scale_score import projection
from panel import metric, reference


def sqlite(opts):
    root = opts.out/"src"
    root.mkdir(parents=True)
    file = root/"sqlite3.c"
    shutil.copyfile(opts.sqlite, file)
    flags = ["clang-18", "-std=c17", "-D_POSIX_C_SOURCE=200809L", "-DSQLITE_OMIT_WINDOWFUNC"]
    database(root, [file], flags)
    subprocess.run([*flags, "-fsyntax-only", file], check=True, timeout=120)
    pin = manifest(root)
    with (opts.out/"oracle.ref").open("w") as stream:
        subprocess.run([opts.reference,root], stdout=stream, check=True, timeout=300)
    target, _ = reference(opts.out/"oracle.ref", {file.name}, {file.name})
    rows = {}
    for mode in ("precise","fast","exhaustive"):
        folder = opts.out/mode
        r = invoke(opts, root, folder, opts.out/("cache-"+mode), mode)
        if manifest(root) != pin or r["quality"]["cache_hits"]:
            raise ValueError("input drift or warm cache")
        files, edges, signature = projection(folder)
        if files != [file.name]:
            raise ValueError("TU inventory")
        raw = [(a[:2],b[:2]) for a,b,k in edges if k=="CALL" and b[4]=="false"]
        rows[mode] = dict(**r, signature=signature, direct=metric(target,set(raw)),
                          duplicate_calls=len(raw)-len(set(raw)))
        write(opts.out/"comparison.json", dict(rows=rows, inputs=pin, machine=machine(opts),
              reference=digest(opts.reference.read_bytes())))
        print(mode, r["seconds"], rows[mode]["direct"], flush=True)


def modes(opts):
    root = opts.out/"src"
    generate(root, 100)
    pin = manifest(root)
    rows = {}
    for mode in ("fast", "precise", "exhaustive"):
        folder = opts.out/mode
        r = invoke(opts, root, folder, opts.out/("cache-"+mode), mode)
        if manifest(root) != pin or r["quality"]["cache_hits"]:
            raise ValueError("input drift or warm cache")
        rows[mode] = r
        print(mode, r["seconds"], r["peak_bytes"], flush=True)
    for mode, r in rows.items():
        files, edges, signature = projection(opts.out/mode)
        r.update(signature=signature, units=len(files), edges=len(edges))
    write(opts.out/"comparison.json", dict(rows=rows, inputs=pin, machine=machine(opts)))


def negative(opts):
    cases = {"header": '#include "absent_phase4.h"\n', "syntax": "int broken( {\n",
             "directive": "#error unsupported_configuration\n"}
    result = {}
    for name, text in cases.items():
        folder = opts.out/name
        root = folder/"src"
        root.mkdir(parents=True)
        good, bad = root/"good.c", root/"bad.c"
        good.write_text("int good(void) { return 3; }\n")
        bad.write_text("int partial(void) { return 1; }\n"+text)
        database(root, [good,bad], ["clang-18", "-std=c17"])
        try:
            invoke(opts, root, folder/"graph", folder/"cache")
        except ValueError as exc:
            if "Clang incomplete" not in str(exc):
                raise
        q = read(folder/"graph/analysis-quality.json")
        text = (folder/"graph/cli.log").read_text()
        result[name] = (q["tus"]==2 and q["clang_tus"]==q["fuzzy_tus"]==1
                        and "non_clang_units" in q["incomplete_reasons"]
                        and "incomplete TU: "+str(bad) in text)
    write(opts.out/"controls.json",result)
    return all(result.values())


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    for field in ("cli","extractor","out","sqlite","reference"):
        p.add_argument("--"+field, type=lambda x: Path(x).resolve(),
                       required=field not in ("sqlite","reference"))
    p.add_argument("--modes", action="store_true")
    opts = p.parse_args()
    if opts.modes:
        if opts.sqlite:
            p.error("select one input")
        modes(opts)
        raise SystemExit(0)
    if opts.sqlite:
        if not opts.reference:
            p.error("reference is required for SQLite")
        sqlite(opts)
    else:
        raise SystemExit(0 if negative(opts) else 1)

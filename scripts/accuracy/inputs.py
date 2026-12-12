"""Only unpack SHA-256 pinned source archives into fresh directories."""

import hashlib
import json
import subprocess
import tarfile
import tempfile
from pathlib import Path

import recipes

HERE = Path(__file__).resolve().parent
TARGETS = json.loads((HERE / "targets.json").read_text())


def digest(path):
    with path.open("rb") as src:
        return hashlib.file_digest(src, "sha256").hexdigest()


def fetch(target, cache, offline):
    cache.mkdir(parents=True, exist_ok=True)
    archive = cache / (target["name"] + ".tar.gz")
    if not archive.exists() and not offline:
        url = f"https://codeload.github.com/{target['repo']}/tar.gz/{target['sha']}"
        with tempfile.NamedTemporaryFile(dir=cache) as tmp:
            subprocess.run(
                ["curl", "--retry", "2", "--max-time", "120", "-fsS", url, "-o", tmp.name],
                check=True,
            )
            if digest(Path(tmp.name)) != target["sha256"]:
                raise ValueError(f"archive digest mismatch: {url}")
            archive.hardlink_to(tmp.name)
    if digest(archive) != target["sha256"]:
        raise ValueError(f"archive digest mismatch: {archive}")
    return archive


def database(root, files, flags):
    if not files:
        raise ValueError("empty compilation database")
    db = []
    for file in files:
        if not file.is_file():
            raise FileNotFoundError(file)
        db.append(dict(directory=str(root), file=str(file), arguments=[*flags, "-c", str(file)]))
    (root / "compile_commands.json").write_text(json.dumps(db, indent=2))
    return db


def prepare(target, dest, cache, offline):
    archive = fetch(target, cache, offline)
    name = target["name"]
    with tarfile.open(archive) as tf:
        prefix = tf.next().name
        if "/" in prefix or not prefix.endswith(target["sha"]):
            raise ValueError("unexpected archive root")
        tf.extractall(dest, filter="data")
    root = dest / "src"
    (dest / prefix).rename(root)
    if target["suite"] == "fixed":
        flags = ["clang", "-std=gnu11", "-I" + str(root)]
        if name == "zlib":
            files = sorted(root.glob("*.c"))
            flags.append("-DHAVE_UNISTD_H")
        elif name == "tinyxml2":
            files = [root / "tinyxml2.cpp"]
            flags = ["clang++", "-std=c++17", "-I" + str(root)]
        else:
            files = [root / "cJSON.c", root / "cJSON_Utils.c"]
    elif target["lang"] == "C":
        files, flags = recipes.build_c_cc(name, root)
    else:
        files, flags = recipes.build_cpp_cc(name, root)
    database(root, files, flags)
    return root

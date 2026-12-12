"""Pack only known audit outputs, never the source archives, binaries or working tree."""

import argparse
import hashlib
import json
from pathlib import Path
import zipfile


def pack(root, output):
    summary = json.loads((root / "summary.json").read_text())
    if summary["status"] not in {"PASS", "FAIL"}:
        raise ValueError("incomplete run")
    paths = {root / "summary.json"}
    for name in summary["results"]:
        if not name or Path(name).name != name or name in {".", ".."}:
            raise ValueError("invalid result name")
        folder = root / name
        for pattern in (
            "error.log",
            "*.oracle.log",
            "*.ref",
            "rejected.log",
            "observations.json",
            "src/compile_commands.json",
            "extended-src/compile_commands.json",
            "*/cli.log",
            "*/differences.json",
            "*/graph/cli.log",
            "*/*/*/graph/cli.log",
        ):
            paths.update(folder.glob(pattern))
    for name in ["order", "callback", "cache", "partial"]:
        for pattern in ["src/*.c", "src/*/*.h", "*/neo4j/*_data.csv"]:
            paths.update((root / name).glob(pattern))
    with zipfile.ZipFile(output, "x", zipfile.ZIP_DEFLATED) as z:
        for p in sorted(paths):
            if not p.resolve().is_relative_to(root.resolve()) or p.is_symlink():
                raise ValueError(f"unexpected path {p}")
            z.write(p, p.relative_to(root))
    with zipfile.ZipFile(output) as z:
        if z.testzip() or len(z.namelist()) != len(paths):
            raise ValueError("zip verification failed")
    with output.open("rb") as f:
        digest = hashlib.file_digest(f, "sha256").hexdigest()
    print(f"{len(paths)} entries, SHA-256 {digest}  {output.name}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    pack(args.root, args.output)

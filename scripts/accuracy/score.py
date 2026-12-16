"""Shared strict checks. No implicit header rows, basename keys or failed-run scores."""

import csv
import json
import os
import re
import subprocess
from collections import Counter
from pathlib import Path

FRONTEND = re.compile(
    r"^\[Frontend\] Hybrid Clang\+CFG: (\d+)/(\d+) TUs via Clang .*?, "
    r"(\d+)/(\d+) fallback to Fuzzy\s*$",
    re.MULTILINE,
)


def write(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True, allow_nan=False) + "\n")


def check_frontend(log, expected):
    rows = FRONTEND.findall(log)
    if len(rows) != 1:
        raise ValueError("missing or ambiguous Clang summary")
    counts = tuple(map(int, rows[0]))
    if expected <= 0 or counts != (expected, expected, 0, expected):
        raise ValueError(
            f"Clang incomplete (ok,total,fallback,total)={counts}; expected {expected}"
        )
    if "parse/compile errors" in log or "fatal error:" in log:
        raise ValueError("Clang reported errors")


def metric(expected, found):
    tp = len(expected & found)
    return dict(
        expected=len(expected),
        found=len(found),
        tp=tp,
        fp=len(found - expected),
        fn=len(expected - found),
        precision=tp / len(found) if found else None,
        recall=tp / len(expected) if expected else None,
        f1=2 * tp / (len(expected) + len(found)) if expected else None,
    )


def units(root):
    db = json.loads((root / "compile_commands.json").read_text())
    files = [Path(row["file"]).relative_to(root).as_posix() for row in db]
    if not files or len(files) != len(set(files)):
        raise ValueError("empty or ambiguous compilation database")
    return set(files)


def reference(path, sources):
    defs = {}
    calls = []
    seen = []
    with path.open() as stream:
        for line in stream:
            fields = line.rstrip("\n").split("\t")
            if fields[0] == "tu":
                _, name = fields
                seen.append(name)
                continue
            kind, file, offset, scope, usr = fields
            key = (scope, usr)
            pos = (file, int(offset))
            if not usr or (scope and scope not in sources):
                raise ValueError(f"invalid reference key {key}")
            if kind == "def":
                if defs.setdefault(key, pos) != pos:
                    raise ValueError(f"conflicting definitions {key}: {defs[key]} and {pos}")
            elif kind == "call":
                if file in sources:
                    calls.append((pos, key))
            else:
                raise ValueError(f"unexpected oracle row {kind}")
    if Counter(seen) != Counter(sources):
        raise ValueError("reference TU coverage mismatch")
    return {(site, defs[k]) for site, k in calls if k in defs}, set(defs.values())


def graph(folder):
    # The export has separate *_header.csv files. Row zero is real data.
    nodes = {}
    with (folder / "neo4j/nodes_data.csv").open(newline="") as stream:
        for row in csv.reader(stream):
            if len(row) < 14 or row[0] in nodes:
                raise ValueError("malformed or duplicate node")
            nodes[row[0]] = row
    if not nodes:
        raise ValueError("empty graph")
    edges = []
    with (folder / "neo4j/edges_data.csv").open(newline="") as stream:
        for a, b, kind in csv.reader(stream):
            if kind in ("CALL", "INDIRECT_CALL"):
                edges.append((nodes[a], nodes[b], kind))
    return nodes, edges


def method_name(row):
    """Compare qualified names only for fixtures labelled by name, never by basename."""
    full = row[3]
    if len(row) > 15 and row[15]:
        return full.removesuffix(":" + row[15])
    return full


def targets(edges, file, line):
    return [b for a, b, k in edges if k == "INDIRECT_CALL" and a[6] == file and int(a[7]) == line]


def score(root, out, ref):
    sources = units(root)
    expected, defs = reference(ref, sources)
    if not expected:
        raise ValueError("no project direct calls in reference")
    nodes, edges = graph(out)

    def pos(row):
        name = Path(row[6])
        if name.is_absolute():
            name = name.relative_to(root)
        if ".." in name.parts or not name.parts:
            raise ValueError(f"invalid project path {name}")
        return name.as_posix(), int(row[9])

    methods = {pos(n) for n in nodes.values() if n[1] == "METHOD" and n[13] == "false"}
    raw = [
        (pos(a), pos(b))
        for a, b, k in edges
        if k == "CALL" and b[13] == "false" and pos(a)[0] in sources
    ]
    found = set(raw)
    expected_headers = {p for p in defs if p[0] not in sources}
    found_headers = {p for p in methods if p[0] not in sources}
    write(out / "header-differences.json", dict(
        missing=sorted(expected_headers - found_headers),
        extra=sorted(found_headers - expected_headers),
    ))
    write(
        out / "differences.json",
        dict(missing=sorted(expected - found), extra=sorted(found - expected)),
    )
    return dict(
        direct=metric(expected, found),
        duplicates=len(raw) - len(found),
        headers=metric(expected_headers, found_headers),
    )


def run_logged(args, log, stdout=None):
    with log.open("w") as err:
        proc = subprocess.run(
            args,
            stdout=stdout or err,
            stderr=err,
            timeout=300,
            env=dict(os.environ, CPG_STRICT_CLANG="1"),
        )
    if proc.returncode:
        raise ValueError(f"{Path(args[0]).name} exit={proc.returncode} ({log.name})")


def analyze(opts, root, out, profile="misra", cache=None, fuzzy=False):
    out.mkdir()
    args = [
        opts.cli,
        root,
        "--compile-commands",
        root / "compile_commands.json",
        "--out",
        out,
        "--profile",
        profile,
    ]
    args += ["--fuzzy"] if fuzzy else ["--extractor", opts.extractor]
    if cache:
        args += ["--cache", cache]
    log = out / "cli.log"
    run_logged(args, log)
    if not fuzzy:
        check_frontend(log.read_text(), len(units(root)))


def evaluate(opts, root, out):
    ref = out.parent / (out.name + ".ref")
    with ref.open("w") as stream:
        run_logged([opts.oracle, root], ref.with_suffix(".oracle.log"), stream)
    analyze(opts, root, out)
    return score(root, out, ref)

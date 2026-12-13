"""Additional C++17 rehearsal for a local Chromium ICU source/common checkout."""
import argparse
import csv
from pathlib import Path
import shutil
import subprocess

from scale import database, digest, invoke, machine, write
from scale_score import projection
from panel import reference, metric


def evaluate(base):
    root = base/"src"
    units = (root/"sources.txt").read_text().splitlines()
    tus = set(units)
    if not tus or len(tus) != len(units):
        raise ValueError("missing or duplicate units")
    conflicts = []
    gold, defs = reference(base/"oracle.ref", tus, tus, unused_conflicts=conflicts)
    targets = {p for p in defs if p[0] not in tus}
    graph = base/"precise"
    files, edges, signature = projection(graph, root)
    if sorted(files) != sorted(units):
        raise ValueError("graph inventory")
    with (graph/"neo4j/nodes_data.csv").open(newline="") as stream:
        headers = {(r[6],int(r[9])) for r in csv.reader(stream)
                   if r[1]=="METHOD" and r[13]=="false" and r[6] not in tus}
    raw = [(a[:2],b[:2]) for a,b,k in edges if k=="CALL" and b[4]=="false" and a[0] in tus]
    result = dict(independent=False, unused_conflicts=conflicts, signature=signature,
                  duplicates=len(raw)-len(set(raw)))
    for key, expected, found in (("direct", gold, set(raw)), ("headers", targets, headers)):
        result[key] = dict(metric=metric(expected,found), extra=sorted(found-expected),
                           missing=sorted(expected-found))
    write(base/"supplement.json",result)
    return result


def run(opts):
    root = opts.out/"src"
    shutil.copytree(opts.common, root)
    files = [root/f for f in (root/"sources.txt").read_text().splitlines()]
    if not files or any(not f.resolve().is_relative_to(root) for f in files):
        raise ValueError("invalid source list")
    flags = ["clang++-18","-std=c++17","-DU_COMMON_IMPLEMENTATION",
             "-DU_ICUDATAENTRY_IN_COMMON","-I"+str(root)]
    database(root,files,flags)
    pin = {str(p.relative_to(root)): digest(p.read_bytes()) for p in root.rglob("*") if p.is_file()}
    info = dict(machine=machine(opts), sources=pin, reference=digest(opts.reference.read_bytes()),
                lines=sum(len(f.read_bytes().splitlines()) for f in files))
    write(opts.out/"input.json",info)
    record = invoke(opts, root, opts.out/"precise", opts.out/"cache")
    write(opts.out/"record.json",record)
    with (opts.out/"oracle.ref").open("w") as stream:
        subprocess.run([opts.reference,root], stdout=stream,check=True,timeout=600)
    if any(digest((root/k).read_bytes())!=v for k,v in pin.items()):
        raise ValueError("input changed")
    result = evaluate(opts.out)
    print(result["direct"]["metric"], result["headers"]["metric"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    for field in ("cli","extractor","reference","common","out"):
        parser.add_argument("--"+field, type=lambda p: Path(p).resolve(),required=True)
    run(parser.parse_args())

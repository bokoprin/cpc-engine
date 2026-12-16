"""Check a scale.py run. Keep development observations separate from certification."""
import argparse
import csv
import json
from pathlib import Path

from scale import digest, manifest, read, write
from quality import VERSION


def projection(folder, source_root=None):
    # Clang embeds absolute source paths in anonymous types, including lambdas.
    # Preserve the relative path, line and column and all external paths.
    prefix = str(source_root.resolve()) + "/" if source_root else None

    def normalize(text):
        return text.replace(prefix, "<root>/") if prefix else text

    # Keep multiplicity; numeric graph ids and export order depend on TU order.
    ids, files, definitions, calls = set(), [], [], []
    with (folder/"neo4j/edges_data.csv").open(newline="") as stream:
        for a,b,k in csv.reader(stream):
            if k in ("CALL", "INDIRECT_CALL"):
                calls.append((a,b,k))
                ids.update((a,b))
    loc = {}
    with (folder/"neo4j/nodes_data.csv").open(newline="") as stream:
        for row in csv.reader(stream):
            if row[1] == "FILE":
                files.append(row[6])
            if row[0] not in ids and row[1] != "METHOD":
                continue
            place = (row[6], int(row[9]), normalize(row[3]), normalize(row[5]), row[13])
            if row[1] == "METHOD":
                definitions.append(place)
            if row[0] in ids:
                loc[row[0]] = place
    edges = sorted((loc[a], loc[b], k) for a,b,k in calls)
    diagnostics = []
    for run in read(folder/"findings.sarif")["runs"]:
        for r in run["results"]:
            sites = []
            for item in r["locations"]:
                p = item["physicalLocation"]
                sites.append((p["artifactLocation"]["uri"], p["region"]))
            diagnostics.append(json.dumps([r["ruleId"], sites, r["properties"].get("confidence")],
                                          sort_keys=True))
    signature = digest(json.dumps([sorted(definitions), edges, sorted(diagnostics)]).encode())
    return files, edges, signature


def expected(root, count, source, header):
    # Reconstruct earlier revisions from the final on-disk fixture. Use raw
    # byte offsets of the spelled calls rather than the generated line count.
    import re
    result = set()
    for i in range(count):
        name = f"unit{i:03}.c"
        data = (root/name).read_bytes()
        if not source and i == 1:
            data = data.replace(b"return left(x);", b"return right(x);", 1)
        for m in re.finditer(rb"return (MIX|right|left)\(x\);", data):
            target = m[1].decode()
            if target == "MIX":
                target = "right" if header else "left"
            result.add((name, m.start(1), "unit000.c", 62 if target == "right" else 17, target))
    if len(result) != 200*count:
        raise ValueError("incomplete fixture")
    return result


def in_budget(t):
    return (type(t["lines"]) is int and t["lines"] >= 1_000_000
            and type(t["seconds"]) in (float, int) and 0 < t["seconds"] <= 1800
            and type(t["peak_bytes"]) is int and 0 < t["peak_bytes"] <= 32*1024**3)


def score(base):
    pin = read(base/"input.json")
    files = [Path(row["file"]).name for row in pin["database"]]
    count = len(files)
    if count < 2 or len(set(files)) != count:
        raise ValueError("invalid TU inventory")
    final = manifest(base/"src")
    results, timings = {}, []
    for label in ("cold1","cold2","cold3","warm","reverse","source","source_clean","header","header_clean"):
        folder = base/label
        r = read(folder/"record.json")
        q = r["quality"]
        raw = read(folder/"resources.json")
        if (q != read(folder/"analysis-quality.json") or q["budget"]["mode"] != "precise"
                or raw["exit"] != 0 or any(raw[k] != r[k] for k in raw)):
            raise ValueError("record mismatch "+label)
        source = label.startswith(("source","header"))
        header = label.startswith("header")
        wanted = ({"unit001.c"} if source else set()) | ({"ops.h"} if header else set())
        revision = {k: final[k] if k in wanted else v for k,v in pin["sources"].items()}
        order = pin["database"][::-1] if label=="reverse" else pin["database"]
        if r["sources"] != revision or r["database"] != order:
            raise ValueError("input drift "+label)
        seen, edges, signature = projection(folder)
        # Only these two C targets are in the fixture. Validate the exact
        # signature suffix rather than accepting arbitrary matching prefixes.
        calls = {(a[0], a[1], b[0], b[1], b[2].removesuffix(":unsigned int (unsigned int)"))
                 for a, b, k in edges if k == "CALL"}
        gold = expected(base/"src", count, source, header)
        hits = {"warm":count, "source":count-1}.get(label,0)
        checks = dict(order=seen == (files[::-1] if label=="reverse" else files),
                      direct=calls==gold and len(edges)==len(gold),
                      cache=(q["cache_hits"],q["cache_misses"])==(hits,count-hits),
                      complete=not q["incomplete_reasons"] and q["clang_tus"]==q["tus"]==count
                      and not q["budget"]["cutoffs"] and q["budget"]["path_5_work"]["visit_cap_skips"]==0)
        if label.startswith("cold"):
            lines = sum(v["lines"] for k,v in r["sources"].items() if k.endswith(".c"))
            timings.append(dict(lines=lines, seconds=r["seconds"], peak_bytes=r["peak_bytes"]))
        results[label] = dict(checks=checks,signature=signature,tp=len(calls&gold),
                              fp=len(calls-gold),fn=len(gold-calls))
        print(label, checks, flush=True)
    def same(a,b):
        return results[a]["signature"] == results[b]["signature"]
    tests = dict(repeat=same("cold1","cold2") and same("cold1","cold3"),
                 reverse=same("cold1","reverse"), warm=same("cold1","warm"),
                 source_edit=same("source","source_clean") and not same("source","warm"),
                 header_edit=same("header","header_clean") and not same("source","header"))
    ok = all(tests.values()) and all(all(row["checks"].values()) for row in results.values())
    capacity = all(in_budget(t) for t in timings)
    write(base/"score.json",dict(independent=False,checks=tests,million=timings,results=results,
                                 capacity=capacity,consistent=ok))
    return ok


def bind(base, report):
    """Bind only measured F checks to the exact development report and binaries."""
    pin = read(base/"input.json")
    result = read(base/"score.json")
    summary = report.read_bytes()
    binaries = json.loads(summary)["binaries"]
    if any(pin["machine"][k] != binaries[k] for k in ("cli","extractor")):
        raise ValueError("benchmark binaries differ")
    if not result["consistent"]:
        raise ValueError("inconsistent results")
    return dict(version=VERSION, summary_sha256=digest(summary), independent=False,
                fixed_machine=True, million=result["million"], **result["checks"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("directory", type=Path)
    parser.add_argument("--report", type=Path, help="development commercial summary.json")
    args = parser.parse_args()
    if not score(args.directory):
        raise SystemExit(1)
    if args.report:
        write(args.directory/"development.json", bind(args.directory, args.report))

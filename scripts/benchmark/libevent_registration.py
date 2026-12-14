"""Development regression for libevent registration, outside the fixed panel."""
import argparse
import csv
import hashlib
import json
import subprocess
from collections import Counter, defaultdict
from pathlib import Path

REV = "5df3037d10556bfcb675bc73e516978b75fc7bc7"
CORE = """buffer bufferevent bufferevent_filter bufferevent_pair bufferevent_ratelim
bufferevent_sock event evmap evthread evutil evutil_rand evutil_time listener log
signal strlcpy select poll epoll""".split()
ID = "evthread_id_fn_"
SITES = {ID: 15, "evdns_getaddrinfo_request::user_cb": 8,
         "evbuffer_file_segment::cleanup_cb": 1, "evdns_server_port::user_callback": 1}
INVALID = {"evthread_notify_drain_eventfd", "evthread_notify_drain_default"}


def extended(root):
    rev = subprocess.check_output(["git", "-C", root, "rev-parse", "HEAD"], text=True)
    if rev.strip() != REV:
        raise ValueError("unexpected libevent version")
    subprocess.run(["git", "-C", root, "diff", "--quiet", "HEAD", "--"], check=True)
    rows = json.loads((root / "compile_commands.json").read_bytes())
    if [Path(r["file"]) for r in rows] != [root / (n + ".c") for n in CORE]:
        raise ValueError("expected original 19-unit panel in original order")
    build = json.loads((root / "build/compile_commands.json").read_bytes())
    for name in ("evdns.c", "evthread_pthread.c"):
        rows.append(next(r for r in build if Path(r["file"]) == root / name))
    return rows


def score(graph):
    with (graph / "neo4j/nodes_data.csv").open(newline="") as f:
        nodes = {r[0]: r for r in csv.reader(f)}
    targets = defaultdict(list)
    with (graph / "neo4j/edges_data.csv").open(newline="") as f:
        for a, b, kind in csv.reader(f):
            if kind == "INDIRECT_CALL":
                targets[a].append(nodes[b][3:4] + nodes[b][6:8])
    sites = []
    invalid = correct = 0
    with (graph / "dispatch-sites.ndjson").open() as f:
        for line in f:
            site = json.loads(line)
            key = str(site["node"])
            name = nodes[key][3]
            if name not in SITES:
                continue
            dest = sorted(targets[key])
            sites.append(dict(site, name=name, targets=dest))
            if name == ID:
                correct += dest == [["evthread_posix_get_id", "evthread_pthread.c", "85"]]
            else:
                invalid += sum(d[0] in INVALID for d in dest)
    counts = Counter(s["name"] for s in sites)
    positions = {(s["tu"], s["file"], s["offset"], s["length"]) for s in sites}
    ok = (counts == SITES and len(positions) == len(sites)
          and correct == SITES[ID] and invalid == 0)
    return dict(passed=ok, counts=counts, exact_id_calls=correct,
                incompatible_edges=invalid, sites=sites)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("root", "cli", "extractor", "out"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    root, out = args.root.resolve(), args.out.resolve()
    rows = extended(root)
    out.mkdir(parents=True, exist_ok=False)
    db = out / "extended.json"
    db.write_text(json.dumps(rows, indent=1))
    graph = out / "graph"
    subprocess.run([args.cli.resolve(), root, "--compile-commands", db, "--extractor",
                    args.extractor.resolve(), "--profile", "misra", "--accuracy",
                    "precise", "--out", graph], check=True)
    result = score(graph)
    quality = json.loads((graph / "analysis-quality.json").read_bytes())
    result["incomplete_reasons"] = quality["incomplete_reasons"]
    result["clang_tus"] = quality["clang_tus"]
    result["passed"] &= result["clang_tus"] == len(rows)
    result.update(revision=REV, units=len(rows),
                  db_sha256=hashlib.sha256(db.read_bytes()).hexdigest())
    (out / "result.json").write_text(json.dumps(result, indent=2))
    return 0 if result["passed"] else 2


if __name__ == "__main__":
    raise SystemExit(main())

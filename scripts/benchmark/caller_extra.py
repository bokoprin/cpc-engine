"""Ten additional development questions. Use git blobs, never execute project code."""
import argparse
from pathlib import Path
import subprocess

from caller_eval import collect, database, score, summarize, write

# Definition, direct callers, expected call sites (all lines in the selected TU).
CASES = {
    "logc": ("f9ea34994bd58ed342d2245cd4110bb5c6790153", "src/log.c", {
        "lock": (84, [140], [148]),
        "unlock": (89, [140], [167]),
        "init_event": (131, [140], [151, 160]),
        "log_add_callback": (115, [126], [127]),
        "log_level_string": (94, [], []),
    }),
    "double": ("98be868ad0adfe5ce33f0893e5e6437a45556490", "double-conversion/bignum.cc", {
        "double_conversion::Bignum::AssignUInt64": (59, [150, 419], [155, 473]),
        "double_conversion::Bignum::AddUInt64": (150, [91], [103, 107]),
        "double_conversion::Bignum::AddBignum": (160, [150], [156]),
        "double_conversion::Bignum::MultiplyByPowerOfTen": (305, [91], [102, 106]),
        "double_conversion::Bignum::Square": (347, [419], [480]),
    }),
}


def run(opts):
    rows = []
    for project, (rev, relative, cases) in CASES.items():
        def git(*args):
            return subprocess.check_output(["git", "-C", opts.sources/project, *args], timeout=30)

        root = opts.out/project/"src"
        root.mkdir(parents=True)
        source = Path(relative)
        files = git("ls-tree", "--name-only", rev, str(source.parent)+"/").decode().splitlines()
        for item in files:
            if item == relative or item.endswith(".h"):
                (root/Path(item).name).write_bytes(git("show", rev+":"+item))
        flags = ["clang", "-std=c11"] if source.suffix == ".c" else ["clang++", "-std=c++17"]
        database(root, [root/source.name], flags)
        queries = collect(opts, root, root.parent/"graph", list(cases), 1)
        for query in queries:
            name = query["symbol"]
            seed, expected, sites = cases[name]
            if [(d["file"], d["line"]) for d in query["definitions"]] != [(source.name, seed)]:
                raise ValueError(("wrong definition", name, query["definitions"]))
            found = set()
            for item in query["candidates"]:
                if item["caller"]["file"] != source.name:
                    continue
                found.add(item["caller"]["line"])
                step = item["path"][0]
                if item["caller"]["line"] in expected and step["site"]["line"] not in sites:
                    raise ValueError(("wrong site", name, step))
            rows.append(dict(project=project, revision=rev, symbol=name, expected=expected,
                             sites=sites, found=sorted(found), counts=score(set(expected), found)))
    result = dict(independent=False, questions=rows, metrics=summarize(rows, "counts"),
                  exact=sum(r["found"] == r["expected"] for r in rows))
    write(opts.out/"results.json", result)
    print(result["exact"], result["metrics"])
    return result["exact"] == len(rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    for name in ("cli", "extractor", "out", "sources"):
        parser.add_argument("--"+name, type=lambda s: Path(s).resolve(), required=True)
    parser.add_argument("--timeout", type=int, default=180)
    raise SystemExit(0 if run(parser.parse_args()) else 1)

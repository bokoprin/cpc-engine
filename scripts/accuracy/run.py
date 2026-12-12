"""Development gate. A nonzero exit is intentional while known accuracy bugs remain."""

import argparse
import os
from pathlib import Path
import subprocess
import sys
import traceback

import corpus
import diagnostics
import regressions
from inputs import TARGETS, digest
from score import write


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("cli", "extractor", "oracle", "out"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--cache", type=Path, default=Path.home() / ".cache/cpc-corpus")
    parser.add_argument("--offline", action="store_true")
    parser.add_argument(
        "--suite", choices=["all", "smoke", "probes", "fixed", "oss", "diag"], default="all"
    )
    opts = parser.parse_args()
    opts.out = opts.out.resolve()
    opts.out.mkdir(parents=True, exist_ok=False)
    os.environ.setdefault("RAYON_NUM_THREADS", "4")
    report = dict(suite=opts.suite, status="RUNNING", results={}, binaries={})
    results = report["results"]
    for key in ["cli", "extractor", "oracle"]:
        file = getattr(opts, key).resolve(strict=True)
        setattr(opts, key, file)
        report["binaries"][key] = digest(file)
    output = opts.out / "summary.json"

    def check(name, function, *args):
        dest = opts.out / name
        dest.mkdir()
        try:
            result = function(opts, dest, *args)
        except (OSError, ValueError, KeyError, IndexError, subprocess.SubprocessError) as exc:
            result = dict(error=str(exc), passed=False)
            (dest / "error.log").write_text(traceback.format_exc())
        results[name] = result
        write(output, report)
        status = (
            "INCOMPLETE"
            if "error" in result
            else "MEASURED"
            if "passed" not in result
            else "PASS"
            if result["passed"]
            else "FAIL"
        )
        print(name, status, result.get("error", result.get("direct", {}).get("f1", "")), flush=True)

    if opts.suite in ("all", "smoke", "probes"):
        for fn in [regressions.partial, regressions.cache]:
            check(fn.__name__, fn)
    if opts.suite in ("all", "probes"):
        for fn in [regressions.order, regressions.callback]:
            check(fn.__name__, fn)
    if opts.suite in ("all", "fixed"):
        for t in TARGETS:
            if t["suite"] == "fixed":
                check(t["name"], corpus.project, t)
        check("fixed_cases", diagnostics.fixed_cases)
        report["fixed_score"] = corpus.fixed_score(results)
        fuzzy = {}
        for name, floor in [("cJSON", 1), ("tinyxml2", 0.53887), ("zlib", 0.90586)]:
            r = results[name].get("fuzzy")
            fuzzy[name] = bool(
                r
                and round(r["direct"]["f1"], 5) >= floor
                and (name != "zlib" or r["headers"]["found"] == 0)
            )
        results["fuzzy_regression"] = dict(passed=all(fuzzy.values()), checks=fuzzy)
        if opts.suite == "all":
            check("zlib_branch", lambda o, d: regressions.zlib_branch(opts.out / "zlib" / "graph"))
    if opts.suite in ("all", "diag"):
        check("diagnostics", diagnostics.diagnostics)
    if opts.suite in ("all", "oss"):
        targets = [t for t in TARGETS if t["suite"] == "oss"]
        for t in targets:
            check(t["name"], corpus.project, t)
        report["oss"] = corpus.oss_summary(targets, results)
        print(report["oss"])
    passed = all(r.get("passed", True) for r in results.values()) and all(
        r["passed"] for r in report.get("oss", {}).values()
    )
    report["status"] = "PASS" if passed else "FAIL"
    write(output, report)
    print(report["status"], output)
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())

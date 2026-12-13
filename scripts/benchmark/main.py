"""Quality measurements on trusted builds. No certification from development data."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ACCURACY = HERE.parent / "accuracy"
sys.path.insert(0, str(ACCURACY))
from inputs import TARGETS, digest
from score import units, write
import gate
import holdout
import panel
import probes
import render


def totals(records):
    return dict(
        tus=sum(r["tus"] for r in records),
        cutoffs=sum(r["budget"]["cutoffs"] for r in records),
        beyond_fast=sum(p["beyond_fast"] for r in records for p in r["budget"]["passes"].values()),
        unresolved=sum(r["unresolved_indirect"] for r in records),
        sites=sum(r["indirect_sites"] for r in records),
        truncated_projects=sum(r["andersen_truncated"] or r["ifds_truncated"] for r in records),
    )


def baseline(opts, dest):
    cmd = [sys.executable, "-B", ACCURACY/"run.py", "--suite","all", "--out",dest,
           "--cli",opts.cli, "--extractor",opts.extractor, "--oracle",opts.oracle]
    if opts.offline:
        cmd.append("--offline")
    if opts.cache:
        cmd.extend(["--cache",opts.cache])
    with (opts.out/"regression.log").open("w") as log:
        rc = subprocess.run(cmd, stdout=log, stderr=subprocess.STDOUT).returncode
    data = probes.read(dest/"summary.json")
    scored = gate.regression(data, TARGETS)
    records = {}
    for t in TARGETS:
        name = t["name"]
        row = data["results"][name]
        if "error" in row:
            records[name] = row
            continue
        path = dest/name
        quality = probes.inspect(path/"graph", len(units(path/"src")), "precise")
        records[name] = dict(direct=row["direct"], headers=row["headers"], quality=quality,
                             duplicates=row["duplicates"])
    scored["checks"]["exit"] = rc == 0
    scored["projects"] = records
    scored["metrics"] = data["results"]["diagnostics"]["metrics"]
    scored["fixed_score"] = data.get("fixed_score")
    return scored


def acceptance(opts, dest):
    result = panel.panel(opts, dest)
    seen = {n.lower() for n in probes.read(HERE/"development.json")}
    result["independent"] = all(
        n.lower() not in seen and row.get("independent") is True
        for n,row in panel.load_list(opts.plan).items())
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--suite", choices=["commercial","smoke","compare","panel"], default="commercial")
    for key in ("cli","extractor","oracle","reference","plan","holdout","freeze","cache","project"):
        p.add_argument("--"+key,type=Path)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--offline", action="store_true")
    p.add_argument("--repeat", type=int, default=3)
    p.add_argument("--timeout",type=int,default=600)
    p.add_argument("--require-release", action="store_true")
    args = p.parse_args()
    if (args.require_release or args.holdout) and args.suite != "commercial":
        p.error("--require-release and --holdout require --suite commercial")
    if args.freeze:
        panel.freeze(args.freeze.resolve(), args.out)
        return 0
    if not (1 <= args.repeat <= 30 and args.timeout > 0):
        p.error("invalid repeat or timeout")
    if args.suite == "panel" and not args.plan:
        p.error("--plan required")
    if args.suite == "compare" and not args.project:
        p.error("--project required")
    if args.plan and args.suite not in ("panel","commercial"):
        p.error("--plan applies only to panel and commercial")
    if args.project and args.suite != "compare":
        p.error("--project applies only to compare")
    os.environ.setdefault("RAYON_NUM_THREADS", "4")
    os.environ["CPG_STRICT_CLANG"] = "1"
    args.out = args.out.resolve()
    args.out.mkdir(parents=True, exist_ok=False)
    report = dict(suite=args.suite, status="RUNNING", sections={}, checks={}, binaries={},
                  release="INCOMPLETE", threads=os.environ["RAYON_NUM_THREADS"])
    sections = report["sections"]
    checks = report["checks"]
    def save():
        write(args.out/"summary.json", report)
        (args.out/"REPORT.md").write_text(render.markdown(report))
    save()
    required = ["cli","extractor"]
    if args.suite == "commercial":
        required.append("oracle")
    if args.holdout:
        required.append("holdout")
    if args.plan:
        required.extend(["reference","plan"])
    try:
        for k in required:
            path = getattr(args,k)
            if not path or not path.is_file():
                raise ValueError("missing --"+k)
            setattr(args,k,path.resolve())
            report["binaries"][k] = digest(path)
        sources = [f for folder in [HERE,ACCURACY] for f in folder.rglob("*")
                   if f.suffix in {".py",".c",".cpp",".json",".sh"}]
        report["protocol"] = hashlib.sha256("".join(
            str(f.relative_to(HERE.parent))+digest(f) for f in sorted(sources)).encode()).hexdigest()
    except (OSError,ValueError) as exc:
        report["status"] = "INCOMPLETE"
        sections["setup"] = dict(error=str(exc))
        save()
        return 2

    def measure(name, fn):
        print("Running",name,flush=True)
        try:
            section = fn(args,args.out/name)
            if not section["checks"]:
                raise ValueError("empty checks")
            if "projects" in section:
                records = [v["quality"] for v in section["projects"].values() if "quality" in v]
                section["totals"] = totals(records)
            for key,value in section["checks"].items():
                checks[name+"/"+key] = value
        except (OSError,ValueError,KeyError,TypeError,IndexError,subprocess.SubprocessError) as exc:
            section = dict(error=str(exc))
            checks[name] = None
        sections[name] = section
        save()

    if args.suite in ("commercial","smoke"):
        measure("dispatch",probes.dispatch)
        measure("callback",lambda o,d: probes.dispatch(o,d,False))
        measure("flow",probes.flow)
        measure("cache", lambda o,d: probes.compare(o,d,o.out/"flow/src"))
    if args.suite == "commercial":
        measure("regression", baseline)
    if args.holdout:
        measure("holdout", holdout.measure)
    if args.plan:
        measure("panel",acceptance)
    if args.suite == "compare":
        measure("timing",lambda o,d: probes.compare(o,d,o.project.resolve()))
    for k,sha in report["binaries"].items():
        path = getattr(args,k)
        if not path.is_file() or digest(path) != sha:
            checks["changed/"+k] = False
    report["status"] = gate.status(checks)
    report["release_checks"] = gate.release_checks(report)
    report["release"] = gate.status(report["release_checks"]) if args.suite == "commercial" else "INCOMPLETE"
    save()
    print("Benchmark", report["status"], "release", report["release"], args.out, flush=True)
    key = "release" if args.require_release else "status"
    return {"PASS":0,"FAIL":1,"INCOMPLETE":2}[report[key]]


if __name__ == "__main__":
    sys.exit(main())

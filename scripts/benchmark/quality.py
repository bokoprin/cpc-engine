"""Versioned, additive decision over a legacy commercial report and independent evidence."""
import argparse
import json
import random
from pathlib import Path
from statistics import mean

import gate

VERSION = "impact-2"
EXIT = {"PASS": 0, "FAIL": 1, "INCOMPLETE": 2}


def counts(rows):
    scores, ps, rs = [], [], []
    tp = fp = fn = empty = 0
    for row in rows:
        if row is None:
            continue
        a, b, c = (row.get(k) for k in ("tp", "fp", "fn"))
        if any(type(x) is not int or x < 0 for x in (a, b, c)):
            raise ValueError("invalid TP/FP/FN")
        if not a + b + c:
            empty += 1
            continue
        scores.append(2*a / (2*a+b+c))
        ps.append(a / (a+b) if a+b else 0)
        if a+c:
            rs.append(a / (a+c))
        tp, fp, fn = tp+a, fp+b, fn+c
    return dict(tp=tp, fp=fp, fn=fn, empty=empty,
                complete=bool(scores) and len(scores) == len(rows),
                minimum=min(scores, default=None), macro=mean(scores) if scores else None,
                micro=2*tp/(2*tp+fp+fn) if scores else None,
                precision=tp/(tp+fp) if tp+fp else None, recall=tp/(tp+fn) if tp+fn else None,
                macro_precision=mean(ps) if ps else None, macro_recall=mean(rs) if rs else None)


def intervals(rows):
    """Fixed-seed percentile intervals, resampling whole projects together."""
    rng = random.Random(1729)
    data = [rows[k] for k in sorted(rows)]
    samples = {s: [] for s in ("precision", "macro_precision", "recall", "macro_recall")}
    for _ in range(2000):
        trial = counts(rng.choices(data, k=len(data)))
        for stat, values in samples.items():
            values.append(trial[stat] or 0)
    bounds = {}
    for key, values in samples.items():
        values.sort()
        bounds[key] = [values[49], values[1950]]
    return bounds


def evaluate(report, plan, evidence):
    checks, metrics = {k: {} for k in "ABCDEFG"}, {}

    def check(group, key, value):
        if value is not None and type(value) is not bool:
            raise ValueError(key)
        checks[group][key] = value

    def limit(group, key, value, floor, *, sample=False):
        if value is not None and (type(value) not in (int, float) or not 0 <= value < float("inf")
                                  or (floor > 1 and type(value) is not int)):
            raise ValueError(key)
        check(group, key, None if value is None or (sample and value < floor) else value >= floor)

    panel = report.get("sections", {}).get("panel", {})
    baseline = report.get("sections", {}).get("regression", {})
    regression = baseline.get("groups", {})
    for name, row in baseline.get("projects", {}).items():
        info = row.get("quality", {})
        work = info.get("budget", {})
        key = "regression/" + name
        if not work:
            check("A", key + "/quality", None)
            continue
        check("A", key + "/complete", not work["cutoffs"] and not info["fuzzy_tus"]
              and not info["andersen_truncated"] and not info["ifds_truncated"])
        skipped = work.get("path_5_work", {}).get("visit_cap_skips")
        check("A", key + "/visit_coverage", True if type(skipped) is int and skipped == 0 else None)
    for label, floor in (("C direct", .995), ("C++ direct", .99), ("C++ headers", .98)):
        group = regression.get(label, {})
        for stat in ("macro", "micro", "minimum"):
            limit("B", "regression/"+label+"/"+stat, group.get(stat),
                  .95 if stat == "minimum" else floor)
        if label == "C++ headers":
            limit("B", "regression/headers/recall", group.get("macro_recall"), .98)
    records = panel.get("projects", {})
    names = {p["name"] for p in plan}
    if len(names) != len(plan) or any(p["lang"] not in ("C", "C++") for p in plan):
        raise ValueError("invalid panel inventory")
    check("A", "inventory", set(records) == names if names else None)
    for lang in ("C", "C++"):
        limit("A", lang+"/projects", sum(p["lang"] == lang for p in plan), 10, sample=True)
    for size, minimum in ((100000, 5), (1000000, 2)):
        limit("A", str(size)+"/projects", sum(p["pin"].get("lines", 0) >= size for p in plan),
              minimum, sample=True)
    limit("A", "projects", len(names), 30, sample=True)
    for p in plan:
        q = records.get(p["name"], {}).get("quality")
        if q:
            n = p["pin"]["tus"]
            check("A", p["name"]+"/coverage", n > 0 and q["tus"] == q["clang_tus"] == n
                  and q["fuzzy_tus"] == 0 and q["budget"]["mode"] == "precise")
            # The visit cap merges or drops arrivals locally, unlike an
            # aborted query. Their equivalence is not certified.
            skipped = q["budget"].get("path_5_work", {}).get("visit_cap_skips")
            check("A", p["name"]+"/visit_coverage",
                  True if type(skipped) is int and skipped == 0 else None)
            check("A", p["name"]+"/complete", q["budget"]["cutoffs"] == 0
                  and not q["andersen_truncated"] and not q["ifds_truncated"])
        else:
            check("A", p["name"]+"/coverage", None)
    for lang, kind, floor in [("C", "direct", .995), ("C++", "direct", .99),
                              ("C++", "headers", .98)]:
        key = lang+"/"+kind
        rows = [records.get(p["name"], {}).get(kind) for p in plan if p["lang"] == lang]
        m = metrics[key] = counts(rows)
        check("B", key+"/coverage", True if m["complete"] else None)
        for stat in ("micro", "macro", "minimum"):
            limit("B", key+"/"+stat, m[stat], .95 if stat == "minimum" else floor)
        if kind == "headers":
            for stat in ("recall", "macro_recall"):
                limit("B", key+"/"+stat, m[stat], .98)

    for group, fields in {
        "A": ["unsupported_explained", "independent_review", "no_silent_failures"],
        "E": ["all_traces", "no_total_miss"],
        "F": ["repeat", "warm", "reverse", "source_edit", "header_edit", "fixed_machine"]
    }.items():
        for field in fields:
            check(group, field, evidence.get(field))

    for key in ("callback", "virtual", "alias", "transfer", "branch", "impact"):
        g = "C" if key in ("callback", "virtual") else "E" if key == "impact" else "D"
        item = evidence.get(key, {})
        rows = item.get("projects", {})
        if not set(rows) <= names:
            raise ValueError("unknown project")
        m = metrics[key] = counts(list(rows.values()))
        m["interval95"] = intervals(rows) if m["complete"] else {}
        limit(g, key+"/projects", len(rows), dict(C=10, D=5, E=20)[g], sample=True)
        check(g, key+"/coverage", True if m["complete"] else None)
        for stat in ("precision", "macro_precision", "recall", "macro_recall"):
            threshold = (.90 if g == "E" else .95) if "precision" in stat else (.95 if g == "D" else .98)
            limit(g, key+"/"+stat, m[stat], threshold)
            lower = m["interval95"].get(stat, [None])[0]
            limit(g, key+"/"+stat+"/lower95", lower, threshold, sample=True)
        if g == "C":
            limit(g, key+"/sites", item.get("sites"), 300, sample=True)
            observed = item.get("observed")
            if observed is not None and (type(observed) not in (int, float) or not 0 <= observed <= 1):
                raise ValueError("observed")
            limit(g, key+"/observed", observed, .98)
        if g == "D":
            limit(g, key+"/positive", m["tp"]+m["fn"], 100, sample=True)
            limit(g, key+"/negative", item.get("negative"), 100, sample=True)
    for key, floor in dict(questions=200, c=80, cpp=80, direct=40, indirect=40,
                           cross_file=40, conditional=40, empty=20, large=40,
                           audited=100).items():
        limit("E", key, evidence.get("impact", {}).get(key), floor, sample=True)
    audit = evidence.get("impact", {})
    if audit.get("audited"):
        if type(audit["verified"]) is not int or not 0 <= audit["verified"] <= audit["audited"]:
            raise ValueError("trace count")
        limit("E", "trace accuracy", audit["verified"]/audit["audited"], .98)
    if audit.get("questions"):
        for key in ("c", "cpp", "direct", "indirect", "cross_file", "conditional", "empty", "large"):
            if audit.get(key, 0) > audit["questions"]:
                raise ValueError("question counts")
        if "c" in audit and "cpp" in audit and audit["c"] + audit["cpp"] != audit["questions"]:
            raise ValueError("language counts")
    runs = evidence.get("million", [])
    limit("F", "runs", len(runs), 3, sample=True)
    for i, run in enumerate(runs):
        limit("F", str(i)+"/lines", run["lines"], 1000000, sample=True)
        for field, cap in (("seconds", 1800), ("peak_bytes", 32*1024**3)):
            check("F", str(i)+"/"+field, 0 < run[field] <= cap)
    legacy = gate.release_checks({"suite": "", "sections": {}, **report})
    for section in ("regression", "holdout"):
        tests = report.get("sections", {}).get(section, {}).get("checks", {})
        for key, value in (tests or {"missing": None}).items():
            check("G", section+"/"+key, value)
    check("G", "independent diagnostic pairs", legacy["independent diagnostic pairs"])
    old = report.get("release", "INCOMPLETE")
    groups = {k: gate.status(v) for k, v in checks.items()}
    decisions = dict(old=old, recomputed=gate.status(legacy), **groups)
    overall = gate.status({k: None if v == "INCOMPLETE" else v == "PASS"
                           for k, v in decisions.items()})
    return dict(version=VERSION, legacy=old, status=overall, groups=groups,
                checks=checks, metrics=metrics, legacy_checks=legacy)


if __name__ == "__main__":
    import hashlib
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--plan", type=Path, required=True)
    parser.add_argument("--evidence", type=Path)
    args = parser.parse_args()
    try:
        raw = (args.directory/"summary.json").read_bytes()
        report = json.loads(raw)
        pin = args.plan.read_bytes()
        if (hashlib.sha256(pin).hexdigest() != report["binaries"]["plan"] or
                json.loads(pin) != json.loads((args.directory/"panel/plan.json").read_bytes())):
            raise ValueError("plan digest mismatch")
        evidence = json.loads(args.evidence.read_bytes()) if args.evidence else {}
        if args.evidence and (evidence["version"] != VERSION or
                              evidence["summary_sha256"] != hashlib.sha256(raw).hexdigest()):
            raise ValueError("unbound evidence")
        result = evaluate(report, json.loads(pin), evidence)
    except (ValueError, KeyError, TypeError, AttributeError, OSError, OverflowError) as exc:
        result = dict(version=VERSION, status="INCOMPLETE", error=str(exc))
    print(json.dumps(result, indent=2, allow_nan=False))
    raise SystemExit(EXIT[result["status"]])

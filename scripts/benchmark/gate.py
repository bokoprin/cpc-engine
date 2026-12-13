"""Pure scoring functions. Unknown or missing evidence must never produce PASS."""
from statistics import mean

PASS, FAIL, INCOMPLETE = "PASS", "FAIL", "INCOMPLETE"


def status(checks):
    if any(v is False for v in checks.values()):
        return FAIL
    return PASS if checks and all(v is True for v in checks.values()) else INCOMPLETE


def aggregate(rows):
    def f1(tp, fp, fn):
        return 2 * tp / (2 * tp + fp + fn)

    scores, recalls = [], []
    tp = fp = fn = 0
    for row in rows:
        if row is None:
            continue
        if not isinstance(row, dict) or any(
            type(row.get(key)) is not int or row[key] < 0 for key in ("tp", "fp", "fn")
        ):
            raise ValueError("invalid metric counts")
        yes, extra, missing = (row[k] for k in ("tp", "fp", "fn"))
        if yes + missing == 0:
            continue
        tp += yes
        fp += extra
        fn += missing
        scores.append(f1(yes, extra, missing))
        recalls.append(yes / (yes + missing))
    return dict(total=len(rows), valid=len(scores), tp=tp, fp=fp, fn=fn,
                macro=mean(scores) if scores else None,
                macro_recall=mean(recalls) if recalls else None,
                micro=f1(tp, fp, fn) if scores else None,
                minimum=min(scores, default=None),
                zero_fill=sum(scores) / len(rows) if rows else None)


def project_scores(plan, results):
    if not plan or set(results) - set(plan):
        raise ValueError("empty plan or unplanned project")
    groups, checks = {}, {}
    for lang, floor in (("C", .995), ("C++", .98)):
        names = [n for n, t in plan.items() if t["lang"] == lang]
        for key in (["direct", "headers"] if lang == "C++" else ["direct"]):
            tag = lang + " " + key
            group = aggregate([results.get(n, {}).get(key) for n in names])
            groups[tag] = group
            value = group["macro" if key == "direct" else "macro_recall"]
            checks[tag] = value >= floor if names and group["valid"] == len(names) else None
    return dict(groups=groups, checks=checks)


def regression(report, targets):
    results = report["results"]
    plan = {t["name"]: t for t in targets if t["suite"] == "oss"}
    expected = {t["name"] for t in targets} | {
        "diagnostics", "cache", "partial", "callback", "order", "fixed_cases",
        "fuzzy_regression", "zlib_branch",
    }
    if len(plan) != 20 or len(expected) != 31 or set(results) != expected:
        raise ValueError("regression inventory mismatch")
    scored = project_scores(plan, {n: results[n] for n in plan})
    checks = scored["checks"]
    checks["fixed"] = report.get("fixed_score") == 10
    checks["all suites"] = report.get("suite") == "all" and report.get("status") == PASS
    for n in sorted(expected - set(plan)):
        checks[n] = results[n].get("passed")
    diag = results["diagnostics"]
    checks["rename"] = diag.get("renamed") == 180 and diag.get("rename_changes") == []
    return scored


def release_checks(report):
    """Commercial acceptance requires additional, independently held-out material."""
    panel = report["sections"].get("panel", {})
    scale = panel.get("scale", {})
    groups = panel.get("groups", {})
    scope = report["suite"] == "commercial"
    checks = {
        "full suite": (report["status"] == PASS if report["status"] != INCOMPLETE else None)
                      if scope else None,
        "independent panel": panel.get("independent") or None,
        "30 projects": True if scale.get("projects", 0) >= 30 else None,
        "5 projects >=100k lines": True if scale.get("over_100k", 0) >= 5 else None,
        "2 projects >=1M lines": True if scale.get("over_1m", 0) >= 2 else None,
        "independent diagnostic pairs": report["sections"].get("holdout", {}).get("eligible") or None,
    }
    for lang in ("C","C++"):
        checks[lang+" >=10"] = True if groups.get(lang+" direct",{}).get("valid",0) >= 10 else None
    for lang, floor in (("C", .995), ("C++", .98)):
        group = groups.get(lang+" direct", {})
        full = group.get("valid") and group["valid"] == group.get("total")
        checks[lang+" micro F1"] = group["micro"] >= floor if full else None
    if "totals" in panel:
        checks["no panel truncation"] = not (panel["totals"]["cutoffs"] or
                                             panel["totals"]["truncated_projects"])
    else:
        checks["no panel truncation"] = None
    return checks

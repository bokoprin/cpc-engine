"""Regression data only. Repeated patterns are not independent samples."""

import json
import re
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor

from fixtures import cases, pairs
from inputs import database
from score import analyze, metric, write


def run_case(opts, root, text, profile, fuzzy=False):
    root.mkdir(parents=True)
    file = root / "case.c"
    file.write_text(text)
    database(root, [file], ["clang", "-std=gnu11"])
    out = root / "graph"
    analyze(opts, root, out, profile=profile, fuzzy=fuzzy)
    rows = json.loads((out / "findings.sarif").read_text())["runs"][0]["results"]
    hits = []
    for row in rows:
        loc = row["locations"][0]["physicalLocation"]
        hits.append(
            (
                row["ruleId"],
                loc["artifactLocation"]["uri"],
                loc["region"]["startLine"],
                row["properties"]["confidence"],
            )
        )
    return sorted(hits)


def fixed_cases(opts, dest):
    scores = {}
    rename = {}
    for mode in ("all", "bug-only", "fuzzy"):
        good = []
        for name, bad, safe in pairs:
            extra = {
                "helper_arg": "static int ratio(int d){return 24/d;}",
                "helper_return": "static int twice(int d){return d+d;}",
                "field": "struct Box {int d;};",
            }.get(name, "")
            flags = []
            for tag, body in [("bad", bad), ("safe", safe)]:
                code = extra + "\nint calc(int n){ int q=(int)((unsigned)n % 4u); " + body + " }\n"
                root = dest / mode / name / tag
                result = run_case(
                    opts, root, code, "all" if mode == "all" else "bug-only", fuzzy=mode == "fuzzy"
                )
                flags.append(any(x[0] == "CWE-369-DIV-ZERO" for x in result))
                if name == "field" and mode == "all":
                    for field in ["count", "width", "value"]:
                        alt = code.replace("int d;", f"int {field};").replace("a.d;", f"a.{field};")
                        change = run_case(opts, root.with_name(tag + field), alt, "all")
                        rename[tag + field] = change == result
            if flags == [True, False]:
                good.append(name)
        scores[mode] = good
    passed = (
        len(pairs) == 12
        and len(scores["all"]) == len(scores["bug-only"]) == 12
        and len(scores["fuzzy"]) >= 3
        and len(rename) == 6
        and all(rename.values())
    )
    return dict(correct_pairs=scores, rename=rename, passed=passed)


def rename_identifiers(code):
    # All names below are private to the synthetic fixtures.
    alt = re.sub(
        r"\b(count|width|size|mode|denom|ptr|buf|arr|val|d|p|o)\b",
        lambda m: "renamed_" + m[0],
        code,
    )
    if alt == code:
        raise ValueError("no identifier changed")
    return alt


def diagnostics(opts, dest):
    def compare(task):
        name, rule, text, line = task
        before = run_case(opts, dest / name, text, "bug-only")
        after = run_case(opts, dest / (name + "_rn"), rename_identifiers(text), "bug-only")
        return name, rule, line, before, after

    tasks = []
    for rule, tag, bad, line, safe, _ in cases:
        tasks.append((tag + "_bad", rule, bad, line))
        tasks.append((tag + "_safe", rule, safe, None))
    if len({t[0] for t in tasks}) != 180:
        raise ValueError("unexpected diagnostic corpus size")
    expected = defaultdict(set)
    observed = defaultdict(set)
    changes = []
    with ThreadPoolExecutor(max_workers=3) as pool:
        rows = list(pool.map(compare, tasks))
    write(dest / "observations.json", rows)
    for name, rule, line, before, after in rows:
        if line:
            expected[rule].add((name, "case.c", line))
        if before != after:
            changes.append(name)
        for rid, uri, location, confidence in before:
            if rid in {t[1] for t in tasks}:
                observed[rid].add((name, uri, location))
    results = {k: metric(v, observed[k]) for k, v in expected.items()}
    passed = (
        len(results) == 4
        and not changes
        and all((m["precision"] or 0) >= 0.95 and m["recall"] >= 0.95 for m in results.values())
    )
    return dict(
        passed=passed,
        metrics=results,
        rename_changes=changes,
        renamed=len(rows),
        patterns=17,
        variants=len(cases),
    )

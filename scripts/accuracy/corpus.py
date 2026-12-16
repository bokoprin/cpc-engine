"""Pinned structural comparisons. No rule findings on real projects are scored."""

import json
import shutil
import statistics

from inputs import HERE, prepare
from score import method_name, analyze, evaluate, graph, score, targets, units, write


def dispatch(edges, requests):
    rows = []
    for file, line, expected in requests:
        nodes = targets(edges, file, line)
        actual = sorted({b[6] + ":" + b[7] if ":" in expected else method_name(b) for b in nodes})
        rows.append(
            dict(
                file=file, line=line, expected=expected, actual=actual, captured=expected in actual
            )
        )
    return rows


def fixed(opts, name, src, dest, result):
    edges = graph(dest / "graph")[1]
    if name == "tinyxml2":
        xml = [
            (798, 2972),
            (805, 2294),
            (1295, 3005),
            (1343, 3012),
            (1393, 3018),
            (1440, 3025),
            (2159, 2982),
            (2166, 2998),
        ]
        checks = dispatch(
            edges,
            [
                (
                    "tinyxml2.cpp",
                    line,
                    "tinyxml2." + ("h" if end == 2294 else "cpp") + ":" + str(end),
                )
                for line, end in xml
            ],
        )
    else:
        checks = []
        if name == "cJSON":
            checks = dispatch(edges, [("cJSON.c", 3136, "malloc"), ("cJSON.c", 3141, "free")])
        db = json.loads((src / "compile_commands.json").read_text())
        driver = "hooks.c" if name == "cJSON" else "stream.c"
        ext = dest / "extended-src"
        shutil.copytree(src, ext)
        db = json.loads(json.dumps(db).replace(str(src), str(ext)))
        shutil.copyfile(HERE / "drivers" / driver, ext / driver)
        file = str(ext / driver)
        db.append(dict(directory=str(ext), file=file, arguments=db[0]["arguments"][:-1] + [file]))
        write(ext / "compile_commands.json", db)
        analyze(opts, ext, dest / "extended")
        edges = graph(dest / "extended")[1]
        requests = (
            [("cJSON.c", 3136, "track_alloc"), ("cJSON.c", 3141, "track_free")]
            if name == "cJSON"
            else [("infback.c", 286, "feed"), ("infback.c", 612, "collect")]
        )
        checks.extend(dispatch(edges, requests))
    result["dispatch"] = checks
    result["passed"] = (
        result["direct"]["expected"] == {"cJSON": 348, "zlib": 300, "tinyxml2": 445}[name]
        and result["direct"]["f1"] == 1
        and all(c["captured"] for c in checks)
    )
    if name == "tinyxml2":
        result["passed"] &= result["headers"]["tp"] == 193 and result["headers"]["fn"] == 0
    analyze(opts, src, dest / "fuzzy", fuzzy=True)
    result["fuzzy"] = score(src, dest / "fuzzy", dest / "graph.ref")


def project(opts, dest, target):
    src = prepare(target, dest, opts.cache, opts.offline)
    result = evaluate(opts, src, dest / "graph")
    result["tus"] = len(units(src))
    if target["suite"] == "fixed":
        fixed(opts, target["name"], src, dest, result)
    if target["name"] == "snappy":
        # Actual implementation lines observed in the pinned six-size round trip.
        observed = {
            1604: 75,
            1621: 70,
            1624: 75,
            1797: 75,
            1799: 70,
            1862: 68,
            1895: 68,
            1902: 82,
            1908: 70,
            1948: 90,
            1959: 82,
            1963: 75,
            1969: 68,
        }
        result["dispatch"] = dispatch(
            graph(dest / "graph")[1],
            [
                ("snappy.cc", line, "snappy-sinksource.cc:" + str(end))
                for line, end in observed.items()
            ],
        )
    return result


def fixed_score(results):
    projects = [results[n] for n in ("cJSON", "zlib", "tinyxml2")]
    cases = results["fixed_cases"]
    if any("error" in r for r in [*projects, cases]):
        return None
    direct = statistics.mean(p["direct"]["f1"] for p in projects)
    indirect = statistics.mean(
        statistics.mean(x["captured"] for x in p["dispatch"]) for p in projects
    )
    diag = len(cases["correct_pairs"]["all"]) / 12
    return 3 * direct + 3 * indirect + 4 * diag


def oss_summary(targets_list, results):
    summary = {}
    for lang in ["C", "C++"]:
        group = [results[t["name"]] for t in targets_list if t["lang"] == lang]
        complete = [r for r in group if "error" not in r]
        f1 = [r["direct"]["f1"] for r in complete]
        headers = [r["headers"]["recall"] for r in complete]
        full = len(group) == len(complete) == 10
        header_mean = statistics.mean(headers) if full and None not in headers else None
        passed = full and statistics.mean(f1) >= (0.99 if lang == "C" else 0.98)
        if lang == "C++":
            sites = results["snappy"].get("dispatch", [])
            passed &= bool(
                header_mean
                and header_mean >= 0.98
                and len(sites) == 13
                and statistics.mean(x["captured"] for x in sites) >= 0.95
            )
        summary[lang] = dict(
            total=len(group),
            complete=len(complete),
            passed=passed,
            direct_f1=statistics.mean(f1) if full else None,
            direct_f1_zero_for_incomplete=sum(f1) / len(group),
            header_recall=header_mean,
            header_recall_zero_for_incomplete=(
                sum(headers) / len(group) if lang == "C++" and None not in headers else None
            ),
        )
    return summary

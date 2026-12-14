"""Recheck a frozen subset against the independent selector's inventory.

This reports build readiness only. It cannot establish selection independence
or validate answers, and does not issue a commercial acceptance decision.
"""
import argparse
import json
import re
import sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "accuracy"))
from inputs import digest
from panel import identify_row, load_list


def inventory(projects, development):
    names, repos, revisions = set(), set(), set()
    used = {name.casefold() for name in development}
    if not projects:
        raise ValueError("empty selection")
    for p in projects:
        name = p["name"].casefold()
        repo = p["repository"].removesuffix(".git").casefold()
        revision = p["revision"]
        if not name or name in names or name in used or repo.rsplit("/", 1)[-1] != name:
            raise ValueError("duplicate, development or mismatched name: " + name)
        if repo in repos or revision in revisions or not re.fullmatch("[0-9a-f]{40}", revision):
            raise ValueError("duplicate repository or invalid/duplicate revision")
        if p["language"] not in ("C", "C++") or not p["scope"].strip():
            raise ValueError("missing scope or invalid language")
        names.add(name)
        repos.add(repo)
        revisions.add(revision)
    return {p["name"]: p for p in projects}


def check(selected, plan):
    if not plan or plan.keys() - selected.keys():
        raise ValueError("missing plan or unregistered project")
    checked = {}
    for name, row in plan.items():
        spec = selected[name]
        pin = identify_row(row)
        if not pin.get("dependencies") or pin != row["pin"]:
            raise ValueError("dependency list missing or build drift: " + name)
        if pin["commit"] != spec["revision"] or row["lang"] != spec["language"]:
            raise ValueError("revision or language differs from selection: " + name)
        checked[name] = pin
    return dict(registered=len(selected), verified=len(checked),
                pending=sorted(selected.keys() - checked.keys()),
                languages=dict(Counter(row["lang"] for row in plan.values())),
                tus=sum(p["tus"] for p in checked.values()),
                lines=sum(p["lines"] for p in checked.values()),
                over_100k=sum(p["lines"] >= 100000 for p in checked.values()),
                over_1m=sum(p["lines"] >= 1000000 for p in checked.values()),
                projects=checked)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("selection", "plan", "report"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    registry = Path(__file__).with_name("development.json")
    sources = [args.selection, args.plan, registry]
    pins = [digest(p) for p in sources]
    selected = inventory(json.loads(args.selection.read_bytes())["projects"],
                         json.loads(registry.read_bytes()))
    report = check(selected, load_list(args.plan))
    if pins != [digest(p) for p in sources]:
        raise ValueError("input list changed during verification")
    report.update(selection_sha256=pins[0], plan_sha256=pins[1], registry_sha256=pins[2])
    with args.report.open("x") as f:
        json.dump(report, f, indent=2)
    print(json.dumps({k: v for k, v in report.items() if k != "projects"}))
    return 2 if report["pending"] else 0


if __name__ == "__main__":
    sys.exit(main())

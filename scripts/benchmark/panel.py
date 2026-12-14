"""Freeze and evaluate trusted local checkouts with a real compilation database."""
import hashlib
import json
import re
import subprocess
from collections import Counter
from pathlib import Path

from gate import project_scores
from inputs import digest
from probes import analyze, read
from score import graph, metric, units, write


def dependency_pin(paths):
    """Hash build inputs separately so headers cannot inflate the TU scale."""
    if not isinstance(paths, list) or not paths or len(paths) != len(set(paths)):
        raise ValueError("empty or duplicate dependencies")
    stamp = hashlib.sha256()
    for name in sorted(paths):
        path = Path(name)
        if not path.is_absolute() or not path.is_file():
            raise ValueError("expected an absolute dependency file path")
        stamp.update(json.dumps([name, str(path.resolve(strict=True)), digest(path)]).encode())
    return dict(count=len(paths), sha256=stamp.hexdigest())


def identify(root, extra, dependencies=None):
    def git(*args):
        return subprocess.check_output(["git", "-C", root, *args], text=True, timeout=60).strip()
    if git("status", "--porcelain", "--untracked-files=no"):
        raise ValueError("tracked sources are dirty")
    names = units(root)
    if not names or len(extra) != len(set(extra)) or set(extra) & names:
        raise ValueError("ambiguous source selection")
    loc = 0
    stamp = hashlib.sha256()
    for name in sorted(names | set(extra)):
        path = (root / name).resolve(strict=True)
        if not path.is_relative_to(root) or path.relative_to(root).as_posix() != name:
            raise ValueError("source outside checkout or noncanonical path")
        data = path.read_bytes()
        stamp.update(json.dumps([name,hashlib.sha256(data).hexdigest()]).encode())
        loc += len(data.splitlines())
    pin = dict(commit=git("rev-parse", "HEAD"), lines=loc, tus=len(names),
               db=digest(root/"compile_commands.json"), sources=stamp.hexdigest())
    if dependencies is not None:
        pin["dependencies"] = dependency_pin(dependencies)
    return pin


def identify_row(row):
    return identify(Path(row["root"]), row.get("included", []), row.get("dependencies"))


def load_list(path):
    rows = read(path)
    if not isinstance(rows, list) or not rows:
        raise ValueError("expected nonempty list")
    plan = {}
    for row in rows:
        name = row["name"]
        if not re.fullmatch("[A-Za-z0-9][A-Za-z0-9_.-]*", name) or name in plan:
            raise ValueError("duplicate or invalid project")
        if row["lang"] not in ("C", "C++"):
            raise ValueError("invalid language")
        plan[name] = row
    return plan


def freeze(path, output):
    plan = load_list(path)
    seen = set()
    for row in plan.values():
        root = (path.parent / row["root"]).resolve(strict=True)
        row["root"] = str(root)
        row["pin"] = identify_row(row)
        sha = row["pin"]["commit"]
        if sha in seen:
            raise ValueError("duplicate checkout")
        seen.add(sha)
    with output.open("x") as f:
        json.dump(list(plan.values()), f, indent=2)
    print("Frozen", len(plan), "projects, SHA256", digest(output))


def reference(path, tus, sources, *, unused_conflicts=None):
    # Keep the release path strict. Supplementary measurements may retain
    # every definition site only when no call uses the ambiguous identity.
    seen, definitions, calls = [], {}, []
    conflicts, referenced = {}, set()
    with path.open() as stream:
        for row in stream:
            fields = row.rstrip("\n").split("\t")
            if fields[0] == "tu":
                _, unit = fields
                seen.append(unit)
                continue
            kind, file, offset, scope, usr = fields
            key, position = (scope,usr), (file,int(offset))
            if not usr or (scope and scope not in tus):
                raise ValueError("invalid reference")
            if kind == "def":
                if definitions.setdefault(key,position) != position:
                    if unused_conflicts is None:
                        raise ValueError(f"conflicting definitions for {key}")
                    conflicts.setdefault(key, {definitions[key]}).add(position)
            elif kind == "call":
                referenced.add(key)
                if file in sources:
                    calls.append((position,key))
            else:
                raise ValueError("invalid reference record")
    if Counter(seen) != Counter(tus):
        raise ValueError("incomplete oracle")
    if referenced.intersection(conflicts):
        raise ValueError("ambiguous target of a call")
    positions = set(definitions.values())
    for key, sites in conflicts.items():
        positions.update(sites)
        unused_conflicts.append(dict(identity=key, sites=sorted(sites)))
    return {(p,definitions[k]) for p,k in calls if k in definitions}, positions


def score_one(opts, row, dest):
    root = Path(row["root"])
    extra = row.get("included", [])
    if identify_row(row) != row["pin"]:
        raise ValueError("input drift")
    dest.mkdir(parents=True)
    ref = dest/"oracle.ref"
    with ref.open("w") as out, (dest/"oracle.log").open("w") as log:
        subprocess.run([opts.reference,root], stdout=out, stderr=log, timeout=opts.timeout, check=True)
    tus = units(root)
    sources = tus | set(extra)
    expected, defs = reference(ref, tus, sources)
    q = analyze(opts, root, dest/"graph")
    nodes, links = graph(dest/"graph")

    def position(node):
        path = Path(node[6])
        if path.is_absolute():
            path = path.relative_to(root)
        if not path.parts or ".." in path.parts:
            raise ValueError("ambiguous graph path")
        return path.as_posix(), int(node[9])

    raw = [(position(a),position(b)) for a,b,k in links
           if k == "CALL" and b[13] == "false" and position(a)[0] in sources]
    methods = {position(n) for n in nodes.values() if n[1] == "METHOD" and n[13] == "false"}
    found = set(raw)
    write(dest/"differences.json", dict(missing=sorted(expected-found), extra=sorted(found-expected)))
    if identify_row(row) != row["pin"]:
        raise ValueError("input changed during measurement")
    return dict(quality=q, direct=metric(expected,found), duplicates=len(raw)-len(found),
                headers=metric({d for d in defs if d[0] not in sources},
                               {m for m in methods if m[0] not in sources}))


def panel(opts, dest):
    plan = load_list(opts.plan)
    pins = [row["pin"] for row in plan.values()]
    if len(set(p["commit"] for p in pins)) != len(plan):
        raise ValueError("duplicate project revision")
    dest.mkdir()
    write(dest/"plan.json",list(plan.values()))
    results = {}
    for name,row in plan.items():
        try:
            result = score_one(opts, row, dest/name)
        except (ValueError, OSError, KeyError, IndexError, subprocess.SubprocessError) as exc:
            result = dict(error=str(exc))
        results[name] = result
        print(name, result.get("error",result.get("direct",{}).get("f1")),flush=True)
        write(dest/"results.json",results)
    scored = project_scores(plan,results)
    scored["projects"] = results
    scored["checks"]["coverage"] = None if any("error" in r for r in results.values()) else True
    scored["scale"] = dict(projects=len(pins), over_100k=sum(p["lines"]>=100000 for p in pins),
                           over_1m=sum(p["lines"]>=1000000 for p in pins))
    return scored

"""Externally labelled, paired educational C snippets. No input is executed."""
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor

from diagnostics import run_case
from probes import read
from score import metric, write

RULES = {"CWE-369-DIV-ZERO", "CWE-415-DOUBLE-FREE", "CWE-416-UAF", "CWE-476-NULL-DEREF"}


def validate(data):
    seen = set()
    cases = []
    for index, pair in enumerate(data["pairs"]):
        rule = pair["rule"]
        if rule not in RULES:
            raise ValueError("unknown diagnostic rule")
        for kind in ("positive","negative"):
            source, renamed = pair[kind], pair[kind+"_renamed"]
            line = pair["line"] if kind == "positive" else None
            if any(not isinstance(s,str) or not s.strip() or len(s)>65536 for s in (source,renamed)):
                raise ValueError("invalid snippet")
            if line is not None and (type(line) is not int or not 1 <= line <= len(source.splitlines())):
                raise ValueError("invalid line")
            if kind == "positive" and line is None:
                raise ValueError("missing positive label")
            if source in seen or renamed in seen or source == renamed:
                raise ValueError("reused snippet")
            seen.update((source,renamed))
            cases.append((str(index)+"-"+kind,rule,line,source,renamed))
    if not cases:
        raise ValueError("missing pairs")
    return cases


def measure(opts,dest):
    data = read(opts.holdout)
    cases = validate(data)
    def check(item):
        key,rule,line,src,alt = item
        a = run_case(opts,dest/key,src,"bug-only")
        b = run_case(opts,dest/(key+"-renamed"),alt,"bug-only")
        return key,rule,line,a,b
    with ThreadPoolExecutor(2) as pool:
        rows = list(pool.map(check,cases))
    write(dest/"observations.json",rows)
    truth, actual = defaultdict(set), defaultdict(set)
    changed = []
    for key,rule,line,a,b in rows:
        if line:
            truth[rule].add((key,"case.c",line))
        if a != b:
            changed.append(key)
        for rid,file,pos,_ in a:
            actual[rid].add((key,file,pos))
    results = {rule:metric(expected,actual[rule]) for rule,expected in truth.items()}
    enough = len(truth)>=3 and all(len(s)>=30 for s in truth.values())
    checks = {rule: (row["precision"] or 0)>=.95 and row["recall"]>=.95
              for rule,row in results.items()}
    checks.update({"coverage": True if enough else None, "rename": not changed})
    return dict(checks=checks, metrics=results, rename_changes=changed,
                eligible=enough and data.get("independent") is True)

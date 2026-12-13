"""Annotate supplementary differences without changing the strict score."""
import argparse
from collections import defaultdict
from pathlib import Path

from scale import read, write


def classify(rows, units, differences):
    seen = []
    definitions = defaultdict(set)
    calls = []
    for row in rows:
        parts = row.rstrip('\n').split('\t')
        if parts[0] == 'tu':
            _, unit = parts
            seen.append(unit)
            continue
        kind, file, offset, scope, usr = parts
        key = (scope, usr)
        pos = (file, int(offset))
        if not usr or (scope and scope not in units):
            raise ValueError('invalid context identity')
        if kind == 'def':
            definitions[key].add(pos)
        elif kind in ('template', 'defaulted'):
            calls.append((pos, key, kind))
        else:
            raise ValueError('unexpected context')
    if not units or sorted(seen) != sorted(set(units)):
        raise ValueError('incomplete TU coverage')
    labels = defaultdict(set)
    for site, key, kind in calls:
        if len(definitions[key]) == 1:
            labels[site, next(iter(definitions[key]))].add(kind)
    results = []
    for side in ('extra', 'missing'):
        for a,b in differences[side]:
            matches = labels[tuple(a),tuple(b)]
            results.append(dict(side=side, site=a, target=b,
                                context=next(iter(matches)) if len(matches)==1 else 'unknown'))
    return results


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    for name in ('base','reference','out'):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    units = (args.base/'src/sources.txt').read_text().splitlines()
    raw = read(args.base/'supplement.json')['direct']
    with args.reference.open() as stream:
        rows = classify(stream, units, raw)
    write(args.out, dict(raw=raw['metric'], differences=rows, independent=False))

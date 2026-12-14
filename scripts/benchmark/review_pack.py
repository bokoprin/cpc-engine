"""Generate blank independent review forms. This never generates passing evidence."""
import argparse
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
KINDS = ('direct', 'indirect', 'cross_file', 'conditional', 'empty')


def allocate(candidates):
    used = {name.casefold() for name in json.loads((HERE/'development.json').read_text())}
    used.update(('icu','ffmpeg','sqlite','sqlite3'))
    revisions = set()
    by_lang = {'C': [], 'C++': []}
    for row in candidates:
        name = row['repository'].split('/')[-1].removesuffix('.git').casefold()
        sha = row['revision']
        if (not name or name in used or not re.fullmatch('[0-9a-f]{40}', sha)
                or sha in revisions or row['language'] not in by_lang):
            raise ValueError('duplicate, development project or invalid pin')
        used.add(name)
        revisions.add(sha)
        by_lang[row['language']].append(row)
    if len(candidates) < 30 or min(map(len,by_lang.values())) < 10:
        raise ValueError('insufficient candidates')
    slots = []
    for lang, rows in by_lang.items():
        for i in range(10):
            for j in range(10):
                slots.append(dict(id=f'E{len(slots)+1:03}', **rows[i],
                                  category=KINDS[j%5], min_lines=[1000000,100000,100000][i]
                                  if i < 3 else 1, db_sha256=None, source_sha256=None,
                                  file=None, symbol=None, line=None, condition=None))
    return slots


def form(slots):
    return [dict(id=s['id'], reviewer=None, targets=None, evidence=None) for s in slots]


def filled(obj, *keys):
    return all(isinstance(obj.get(k),str) and obj[k].strip() for k in keys)


def _compare(slot, a, b=None):
    """Validate each supplied label. [] is a reviewed empty set, null is unknown."""
    if not filled(slot, 'file', 'symbol', 'condition'):
        return 'incomplete'
    if type(slot.get('line')) is not int or slot['line'] < 1:
        return 'incomplete'
    if not all(re.fullmatch('[0-9a-f]{64}', slot.get(k) or '')
               for k in ('db_sha256','source_sha256')):
        return 'incomplete'
    labels = []
    for row in ((a, b) if b is not None else (a,)):
        if (row.get('id') != slot['id'] or not filled(row, 'reviewer', 'evidence')
                or not isinstance(row.get('targets'), list)):
            return 'incomplete'
        entries = set()
        for t in row['targets']:
            if (not isinstance(t,dict) or type(t.get('line')) is not int or t['line'] < 1
                    or not filled(t, 'file', 'symbol', 'relation', 'path_evidence')):
                return 'incomplete'
            entries.add((t['file'], t['line'], t['symbol'], t['relation']))
        if len(entries) != len(row['targets']):
            return 'incomplete'
        labels.append(entries)
    if b is None:
        if not re.fullmatch(r'gemini-[a-z0-9]+(?:[.-][a-z0-9]+)*', a['reviewer']):
            return 'incomplete'
        if (slot['category'] == 'empty') != (not labels[0]):
            return 'check_category'
        return 'reviewed'
    if a['reviewer'].strip().casefold() == b['reviewer'].strip().casefold():
        return 'incomplete'
    if labels[0] != labels[1]:
        return 'arbitrate'
    if (slot['category']=='empty') != (not labels[0]):
        return 'check_category'
    return 'agreement'


def compare(slot, a, b):
    if b is None:
        return 'incomplete'
    return _compare(slot, a, b)


def reconcile(slots, left, right, *, gemini=False):
    def index(rows):
        table = {row['id']: row for row in rows}
        if len(table) != len(rows):
            raise ValueError('duplicate review ID')
        return table
    if gemini:
        ids, a = index(slots), index(left)
        if right is not None or not ids or ids.keys() != a.keys():
            raise ValueError('expected one complete Gemini packet')
        if len({row.get('reviewer') for row in left}) != 1:
            raise ValueError('mixed reviewers')
        return {key: _compare(slot, a[key]) for key, slot in ids.items()}
    ids, a, b = map(index, (slots, left, right))
    if not ids or ids.keys() != a.keys() or ids.keys() != b.keys():
        raise ValueError('question mismatch')
    return {key: compare(slot, a[key], b[key]) for key, slot in ids.items()}


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    parser.add_argument('candidates', type=Path, help='pins, or a review directory with --check')
    parser.add_argument('out', type=Path)
    args = parser.parse_args()
    if args.check:
        result = reconcile(*(json.loads((args.candidates/(name+'.json')).read_text())
                             for name in ('questions','review-a','review-b')))
        with args.out.open('x') as stream:
            json.dump(result, stream, indent=2)
        raise SystemExit(0 if all(v=='agreement' for v in result.values()) else 2)
    slots = allocate(json.loads(args.candidates.read_text()))
    args.out.mkdir(parents=True)
    for name, rows in [('questions',slots), ('review-a',form(slots)), ('review-b',form(slots))]:
        (args.out/(name+'.json')).write_text(json.dumps(rows, indent=2)+'\n')

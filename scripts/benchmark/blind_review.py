"""Prepare neutral E forms and recheck frozen inputs. Never certifies reviewers."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import secrets

from review_pack import KINDS, filled, form, reconcile

PUBLIC = ('language', 'repository', 'revision', 'file', 'symbol', 'line', 'condition')
DB = 'compile_commands.json'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def inventory(root):
    if root.is_symlink() or not root.is_dir():
        raise ValueError('expected a staged source directory')
    files = {}
    for path in sorted(root.rglob('*')):
        if path.is_symlink():
            raise ValueError('symlink in input')
        if path.is_dir():
            continue
        if not path.is_file():
            raise ValueError('non-file in input')
        data = path.read_bytes()
        lines = data.count(b'\n') + int(bool(data) and not data.endswith(b'\n'))
        files[path.relative_to(root).as_posix()] = (digest(data), lines)
    if DB not in files:
        raise ValueError('missing compilation database')
    db = files.pop(DB)[0]
    if not files:
        raise ValueError('empty source tree')
    return files, dict(db_sha256=db, source_sha256=digest(json.dumps(files, sort_keys=True).encode()))


def location(row, files):
    if (not isinstance(row, dict) or not filled(row, 'file', 'symbol')
            or type(row.get('line')) is not int or not 1 <= row['line'] <= files.get(row['file'], ('', 0))[1]):
        raise ValueError('unknown source location')


def freeze(questions, inputs, *, sealed=False):
    revisions = {}
    slots = []
    for q in questions:
        rev = q['revision']
        if (not re.fullmatch('[0-9a-f]{40}', rev) or q['category'] not in KINDS
                or not filled(q, 'id', 'condition', 'repository') or q['language'] not in ('C','C++')):
            raise ValueError('invalid question')
        if rev not in revisions:
            revisions[rev] = inventory(inputs/rev)
        files, pins = revisions[rev]
        location(q, files)
        if sealed and (not filled(q, 'original_id') or not re.fullmatch('[a-f0-9]{32}', q['id'])):
            raise ValueError('expected sealed question')
        if any(q.get(k) != v and (sealed or q.get(k) is not None) for k, v in pins.items()):
            raise ValueError('input digest mismatch')
        slots.append({**{k:q[k] for k in PUBLIC}, **pins, 'category':q['category'], 'id':q['id']})
    if not slots or len({s['id'] for s in slots}) != len(slots):
        raise ValueError('empty inventory or duplicate ID')
    return slots, revisions


def prepare(questions, inputs, out):
    slots, _ = freeze(questions, inputs)
    for slot in slots:
        slot['original_id'] = slot['id']
        slot['id'] = secrets.token_hex(16)
    secrets.SystemRandom().shuffle(slots)
    packet = [{k:v for k,v in s.items() if k not in ('category','original_id')} for s in slots]
    out.mkdir(parents=True)
    (out/'private.json').write_bytes(json.dumps(slots, indent=2).encode())
    folder = out/'packet'
    folder.mkdir()
    (folder/'questions.json').write_bytes(json.dumps(packet, indent=2).encode())
    (folder/'answers.json').write_bytes(json.dumps(form(packet), indent=2).encode())
    return digest((out/'private.json').read_bytes())


def check(private, pin, inputs, left, right, *, gemini=False):
    data = private.read_bytes()
    if digest(data) != pin:
        raise ValueError('changed question manifest')
    slots, revisions = freeze(json.loads(data), inputs, sealed=True)
    results = reconcile(slots, left, right, gemini=gemini)
    by_id = {s['id']:s for s in slots}
    for row in left + ([] if gemini else right):
        if isinstance(row.get('targets'), list):
            for target in row['targets']:
                location(target, revisions[by_id[row['id']]['revision']][0])
    return results


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('questions', type=Path)
    parser.add_argument('inputs', type=Path)
    parser.add_argument('out', type=Path)
    checks = parser.add_mutually_exclusive_group()
    checks.add_argument('--gemini', nargs=2, metavar=('PIN', 'ANSWERS'))
    checks.add_argument('--check', nargs=3, metavar=('PIN','LEFT','RIGHT'))
    args = parser.parse_args()
    if args.gemini:
        pin, path = args.gemini
        answers = json.loads(Path(path).read_bytes())
        result = check(args.questions, pin, args.inputs, answers, None, gemini=True)
        with args.out.open('x') as stream:
            json.dump(dict(profile='gemini-1', reviewer=answers[0]['reviewer'],
                           results=result), stream, indent=2)
        raise SystemExit(0 if all(v == 'reviewed' for v in result.values()) else 2)
    if not args.check:
        print(prepare(json.loads(args.questions.read_bytes()), args.inputs, args.out))
    else:
        pin, *paths = args.check
        result = check(args.questions, pin, args.inputs, *(json.loads(Path(p).read_bytes()) for p in paths))
        with args.out.open('x') as stream:
            json.dump(result, stream, indent=2)
        raise SystemExit(0 if all(v=='agreement' for v in result.values()) else 2)

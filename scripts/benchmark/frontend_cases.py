"""Replay the phase 6 single-review C++ cases. Development evidence only."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'accuracy'))
from inputs import database
from score import check_frontend, graph, run_logged, write


def definition(nodes, source, fragment):
    # The graph uses bytes and may start at the name inside a template.
    if not fragment or source.count(fragment) != 1:
        raise ValueError('definition fragment must occur exactly once')
    start = source.encode().index(fragment.encode())
    end = start + len(fragment.encode())
    hits = [row for row in nodes.values() if row[1] == 'METHOD' and row[13] == 'false'
            and row[6] == 'src.cpp' and start <= int(row[9]) < end <= int(row[10])]
    return hits[0] if len(hits) == 1 else None


def predict(folder, case):
    nodes, edges = graph(folder)
    caller, dest = [definition(nodes, case['source'], case[k]) for k in ('caller', 'dest')]
    if caller is None or dest is None:
        return None
    return int(any(kind in ('CALL', 'INDIRECT_CALL') and b[0] == dest[0]
                   and a[6] == caller[6] and int(caller[9]) <= int(a[9]) < int(caller[10])
                   for a, b, kind in edges))


def run(opts):
    groups = json.loads(Path(__file__).with_suffix('.json').read_bytes())
    scores = {}
    opts.out.mkdir(parents=True)
    for group, cases in groups.items():
        rows = []
        for i, case in enumerate(cases):
            root = opts.out / group / str(i)
            root.mkdir(parents=True)
            file = root / 'src.cpp'
            file.write_bytes(case['source'].encode())
            flags = ['clang++-18', '-std=c++17']
            run_logged([*flags, '-fsyntax-only', file], root / 'syntax.log')
            database(root, [file], flags)
            row = dict(index=i, gold=case['answer'])
            for mode, extra in [('clang', ['--extractor', opts.extractor]), ('fuzzy', ['--fuzzy'])]:
                folder = root / mode
                log = root / (mode + '.log')
                run_logged([opts.cli, root, '--compile-commands', root / 'compile_commands.json',
                            '--accuracy', 'precise', '--out', folder, *extra], log)
                if mode == 'clang':
                    check_frontend(log.read_text(), 1)
                quality = json.loads((folder / 'analysis-quality.json').read_bytes())
                if quality['tus'] != 1 or quality[mode + '_tus'] != 1:
                    raise ValueError('unexpected frontend')
                row[mode] = predict(folder, case)
            rows.append(row)
        scores[group] = rows
        print(group, len(rows), {k: [r['index'] for r in rows if r[k] != r['gold']]
                                 for k in ('clang', 'fuzzy')})
    write(opts.out / 'scores.json', scores)
    return all(r[k] == r['gold'] for rows in scores.values() for r in rows for k in ('clang', 'fuzzy'))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ('cli', 'extractor', 'out'):
        parser.add_argument('--' + field, type=lambda x: Path(x).resolve(), required=True)
    raise SystemExit(0 if run(parser.parse_args()) else 2)

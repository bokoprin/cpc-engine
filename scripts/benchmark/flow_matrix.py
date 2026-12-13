"""Closed-world alias and branch controls. Each row has one labelled statement."""
import argparse
from pathlib import Path
import subprocess

from scale import database, read, write
from probes import analyze, edge_lines, metric


def fixture():
    lines = ['#include <stdio.h>', 'int step(int x) { return x + 1; }']
    calls, labels = [], []
    for i in range(100):
        one, two = ('x','y') if i % 2 else ('y','x')
        lines.extend([f'int f{i}(int flag, int x, int y) {{',
                      f'  int *p = &{one};', '  int *q = p;', f'  int *r = &{two};'])
        prev = 'q'
        for depth in range(i % 4):
            lines.append(f'  int *u{depth} = {prev};')
            prev = f'u{depth}'
        guard = len(lines)+1
        cond = 'flag' if i % 3 else '!flag'
        lines.extend([f'  if ({cond}) {{', f'    *{prev} = step({one});',
                      '  } else {', f'    *r = step({two});', '  }',
                      '  return x - y;', '}'])
        labels.append((f'f{i}::',prev,guard))
        for flag in [0,1]:
            left = bool(flag) == bool(i % 3)
            value = i - 2*i + (1 if left == (one=='x') else -1)
            calls.append((f'printf("%d\\n", f{i}({flag},{i},{2*i}));',value))
    lines += ['int main(void) {', *(c for c,_ in calls), 'return 0;', '}']
    return '\n'.join(lines)+'\n', labels, [v for _,v in calls]


def score(yes, no, actual):
    if yes & no or len(yes)<100 or len(no)<100:
        raise ValueError('invalid label inventory')
    return dict(**metric(yes, actual & (yes|no)), tn=len(no-actual), negative=len(no))


def run(opts):
    root, out = opts.out/'src', opts.out/'graph'
    root.mkdir(parents=True)
    code, labels, expected = fixture()
    file = root/'case.c'
    file.write_text(code)
    flags = ['clang-18','-std=c17']
    database(root, [file], flags)
    exe = opts.out/'observe'
    subprocess.run([*flags,file,'-o',exe], check=True, timeout=30)
    values = subprocess.check_output([exe], text=True, timeout=10).splitlines()
    if list(map(int,values)) != expected:
        raise ValueError('runtime disagrees with labels')
    quality = analyze(opts,root,out,points=True)
    points = read(out/'points-to.json')
    cfg = {(a,b) for a,b,k in edge_lines(out) if k=='CFG'}
    alias, distinct, same, reach, separate = set(), set(), set(), set(), set()
    for prefix,last,g in labels:
        p,q,r = (prefix+k for k in ('p',last,'r'))
        alias.add((p,q))
        distinct.add((q,r))
        for a,b in ((p,q),(q,r)):
            if not points[a] or not points[b]:
                raise ValueError('missing points-to observation')
            if set(points[a]) & set(points[b]):
                same.add((a,b))
        reach.update([(g,g+1),(g,g+3)])
        separate.update([(g+1,g+3),(g+3,g+1)])
    results = dict(alias=score(alias,distinct,same), branch_cfg=score(reach,separate,cfg))
    write(opts.out/'result.json', dict(independent=False, quality=quality, metrics=results,
          executions=len(values), labels=labels, expected=expected))
    print(results)
    if any(m['f1'] != 1 for m in results.values()):
        raise SystemExit(1)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    for name in ('cli','extractor','out'):
        parser.add_argument(name, type=lambda x: Path(x).resolve())
    args = parser.parse_args()
    args.timeout = 120
    run(args)

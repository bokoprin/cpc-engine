"""Exhaustive binary inputs for generated closed-world dispatch programs."""
import argparse
from pathlib import Path
import subprocess

from scale import database, write
from probes import analyze, graph, metric


def program(virtual, count=50):
    lines = ['#include <stdio.h>']
    main = ['int main(void) {']
    truth = {}
    for i in range(count):
        a, b = 2*i+1, 2*i+2
        if virtual:
            lines += [
                f'struct T{i} {{ virtual int f() const = 0; }};',
                f'struct A{i} final : T{i} {{ int f() const override {{ return {a}; }} }};',
                f'struct B{i} final : T{i} {{ int f() const override {{ return {b}; }} }};']
            setup = f'A{i} x; B{i} y; T{i}& r=x; const T{i}* p=&y; T{i}& s=r;'
            calls = ['x.f()', 'p->f()', 'r.f()', 's.f()', 'y.f()', '(v ? r : *p).f()']
        else:
            lines += [f'int a{i}(void) {{ return {a}; }}', f'int b{i}(void) {{ return {b}; }}']
            setup = (f'typedef int (*F)(void); F x=a{i}, y=b{i}; F r=x; F s=r; '
                     f'F p=x; p=y; F q=x; if (!v) q=y;')
            calls = ['x()', 'p()', 'r()', 's()', 'y()', 'q()']
        labels = {a: len(lines)-1, b: len(lines)}
        lines.append(f'void run{i}(int v) {{ {setup}')
        for family, expr in enumerate(calls):
            lines.append(f'printf("%d %d %d\\n", __LINE__, v, {expr});')
            for v in (0, 1):
                target = [a,b,a,a,b,a if v else b][family]
                truth[len(lines), v] = (target, labels[target], family)
        lines.append('}')
        main.append(f'run{i}(0); run{i}(1);')
    return '\n'.join(lines+main+['return 0;', '}'])+'\n', truth


def run(opts, virtual):
    dest = opts.out / ('virtual' if virtual else 'callback')
    root = dest/'src'
    root.mkdir(parents=True)
    file = root/('case.cpp' if virtual else 'case.c')
    code, truth = program(virtual)
    file.write_text(code)
    flags = ['clang++-18','-std=c++17'] if virtual else ['clang-18','-std=c17']
    database(root, [file], flags)
    exe = dest/'observe'
    subprocess.run([*flags, file, '-o', exe], check=True, timeout=60)
    rows = subprocess.check_output([exe], text=True, timeout=20).splitlines()
    observed = sorted(tuple(map(int, row.split())) for row in rows)
    if observed != sorted((line,v,t) for (line,v),(t,_,_) in truth.items()):
        raise ValueError('runtime disagrees with labels')
    write(dest/'truth.json', [(*k,*v) for k,v in truth.items()])
    out = dest/'graph'
    quality = analyze(opts, root, out)
    if quality['indirect_sites'] != len(truth)//2:
        raise ValueError('indirect site inventory')
    sites = {line: family for (line,_),(_,_,family) in truth.items()}
    expected = {(line,file.name,pos) for (line,_),(_,pos,_) in truth.items()}
    actual = {(int(a[7]),b[6],int(b[7])) for a,b,k in graph(out)[1]
              if k == 'INDIRECT_CALL' and a[6] == file.name and int(a[7]) in sites}
    def group(data, i):
        return {row for row in data if sites[row[0]] == i}
    m = metric(expected,actual)
    result = dict(independent=False, quality=quality, sites=len(sites), metric=m,
                  by_family=[metric(group(expected,i),group(actual,i)) for i in range(6)],
                  observed_target_recall=m['recall'], executions=len(rows),
                  missing=sorted(expected-actual), extra=sorted(actual-expected))
    write(dest/'result.json', result)
    print(dest.name, m)
    return actual == expected


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    for name in ['cli','extractor','out']:
        parser.add_argument(name, type=lambda x: Path(x).resolve())
    args = parser.parse_args()
    args.timeout = 120
    results = [run(args, virtual) for virtual in (False, True)]
    if not all(results):
        raise SystemExit(1)

"""Development-only dynamic capture. Only run verified, pinned libraries with local sample inputs."""
import argparse
import json
from collections import Counter, defaultdict
from pathlib import Path
import re
import shutil
import subprocess

from scale import read, write
from inputs import TARGETS, prepare, digest, HERE
from probes import graph, analyze

OBS = Path(__file__).resolve().parent/'observed'
PROGRAMS = {'cJSON': HERE/'drivers/hooks.c', 'zlib': HERE/'drivers/stream.c',
            'http-parser': OBS/'http-parser.c', 'parson': OBS/'parson.c',
            'tinyxml2': OBS/'tinyxml2.cpp', 'snappy': OBS/'snappy.cpp'}


def execute(cmd, **kwargs):
    return subprocess.run(cmd, check=True, timeout=120, text=True, **kwargs)


def definitions(symbols, db, root):
    expected = [Path(row['file']).relative_to(root).as_posix() for row in db]
    seen, index, sites = [], defaultdict(set), defaultdict(set)
    for row in symbols.splitlines():
        fields = row.split('\t')
        if fields[0]=='tu':
            seen.append(fields[1])
        elif fields[0]=='site':
            _, file, offset, line, column = fields
            sites[file,int(line)].add((int(offset),int(column)))
        else:
            kind, file, offset, line, name = fields
            if kind!='symbol' or not name:
                raise ValueError('invalid symbol')
            index[name,file].add((file,int(line),int(offset)))
    if sorted(seen)!=sorted(expected):
        raise ValueError('symbol TU inventory')
    return index, sites


def identify_site(sites, location):
    file, line, column = location
    choices = sites.get((file,line),set())
    positions = {offset for offset,_ in choices}
    if len(positions)>1:
        positions = {offset for offset,col in choices if col==column and column>0}
    if len(positions)==1:
        return file,line,next(iter(positions))
    return None


def trace(root, out, db, oracle):
    symbols = execute([oracle, root, '--symbols'], capture_output=True).stdout
    (out/'symbols.tsv').write_text(symbols)
    index, sites = definitions(symbols, db, root)
    obj = out/'observer.o'
    execute(['clang-18','-c',OBS/'observer.c','-o',obj])
    objs = [obj]
    for i,row in enumerate(db):
        obj = out/f'unit{i}.o'
        execute([*row['arguments'], '-fsanitize-coverage=trace-pc,indirect-calls',
                 '-o', obj], cwd=root)
        objs.append(obj)
    exe = out/'roundtrip'
    execute(['clang++-18','-no-pie',*objs,'-o',exe,'-lm'])
    raw = execute([exe], cwd=out, capture_output=True).stderr.splitlines()
    if not raw or not all(re.fullmatch('0x[0-9a-f]+ 0x[0-9a-f]+', row) for row in raw):
        raise ValueError('missing or malformed observation')
    pairs = Counter(tuple(row.split()) for row in raw)
    ids = sorted({a for pair in pairs for a in pair})
    locs = execute(['llvm-symbolizer-18','--output-style=JSON','--obj',exe],
                   input='\n'.join(ids)+'\n',capture_output=True)
    def location(row):
        items = json.loads(row)['Symbol']
        if len(items)!=1 or not items[0].get('Line'):
            return None
        item = items[0]
        file = Path(item['FileName'])
        if not file.is_absolute() or not file.resolve().is_relative_to(root):
            return None
        return file.resolve().relative_to(root).as_posix(),item['Line'],item['Column']
    mapping = dict(zip(ids,map(location,locs.stdout.splitlines()),strict=True))
    names = execute(['nm','--defined-only',exe], capture_output=True)
    address = defaultdict(set)
    for row in names.stdout.splitlines():
        parts = row.split(maxsplit=2)
        if len(parts)==3 and parts[1] in ('T','t','W','w'):
            address[int(parts[0],16)].add(parts[2])
    internal = Counter()
    excluded = Counter()
    for (a,b),n in pairs.items():
        site, target = mapping[a],mapping[b]
        if site is None or target is None:
            excluded['caller' if site is None else 'target'] += n
        else:
            site = identify_site(sites,site)
            if site is None:
                excluded['ambiguous_or_unknown_site'] += n
                continue
            options = {pos for key in address[int(b,16)] for pos in index[key,target[0]]}
            if len(options)!=1:
                excluded['ambiguous_or_unknown_symbol'] += n
            else:
                internal[site,next(iter(options))] += n
    if not internal:
        raise ValueError('no internal observations')
    return internal, dict(excluded)


def measure(opts, name):
    target = next(t for t in TARGETS if t['name']==name)
    out = opts.out/name
    out.mkdir(parents=True)
    root = prepare(target,out,opts.cache,True)
    driver = root/('observe'+PROGRAMS[name].suffix)
    shutil.copyfile(PROGRAMS[name],driver)
    path = root/'compile_commands.json'
    db = read(path)
    args = db[0]['arguments']
    if args[-2] != '-c':
        raise ValueError('unexpected build recipe')
    db.append(dict(directory=str(root),file=str(driver),arguments=[*args[:-1],str(driver)]))
    for row in db:
        a = row['arguments']
        cc = 'clang++-18' if a[0]=='clang++' else 'clang-18'
        row['arguments'] = [cc,'-O0','-g','-fno-inline','-fno-pie',*(s for s in a[1:] if not s.startswith('-O'))]
    write(path,db)
    observed, excluded = trace(root,out,db,opts.oracle)
    write(out/'observed.json',dict(archive=target['sha256'], driver=digest(driver),
          excluded_events=excluded, pairs=[(a,b,n) for (a,b),n in sorted(observed.items())]))
    folder = out/'graph'
    q = analyze(opts,root,folder)
    edges = graph(folder)[1]
    actual = {((a[6],int(a[7]),int(a[9])),(b[6],int(b[7]),int(b[9]))) for a,b,k in edges
              if k=='INDIRECT_CALL' and b[13]=='false'}
    missing = set(observed)-actual
    result = dict(independent=False,quality=q, observed=len(observed), captured=len(observed)-len(missing),
                  sites=len({s for s,t in observed}), missing=sorted(missing), excluded_events=excluded)
    write(out/'result.json',result)
    print(name,result['captured'],len(observed),excluded,flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    for field in ('cli','extractor','oracle','out'):
        parser.add_argument(field,type=lambda p: Path(p).resolve())
    parser.add_argument('--cache',type=Path,default=Path.home()/'.cache/cpc-corpus')
    parser.add_argument('--project',choices=PROGRAMS)
    args = parser.parse_args()
    args.timeout = 180
    for key in ([args.project] if args.project else PROGRAMS):
        measure(args,key)
    checked = [args.project] if args.project else PROGRAMS
    results = [read(args.out/key/'result.json') for key in checked]
    if any(row['missing'] for row in results):
        raise SystemExit(1)
    if any(row['excluded_events'] or row['quality']['incomplete_reasons'] for row in results):
        raise SystemExit(2)

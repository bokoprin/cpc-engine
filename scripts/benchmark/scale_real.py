"""Supplementary whole-project cold/warm comparison. Use a trusted build tree."""
import argparse
from pathlib import Path

from scale import digest, invoke, machine, read, write
from scale_score import projection
from panel import metric, reference


def inventory(root):
    db = root/'compile_commands.json'
    sources = {}
    for row in read(db):
        directory = Path(row['directory'])
        if not directory.is_absolute():
            raise ValueError('expected absolute build directory')
        path = (directory/row['file']).resolve(strict=True)
        key = path.relative_to(root).as_posix()
        if key in sources:
            raise ValueError('repeated TU')
        data = path.read_bytes()
        sources[key] = dict(lines=len(data.splitlines()),sha256=digest(data))
    if not sources:
        raise ValueError('no units')
    return dict(database=digest(db.read_bytes()),sources=sources,
                lines=sum(s['lines'] for s in sources.values()))


def summarize(root, folder, pin, oracle=None):
    tus = set(pin['sources'])
    files, edges, signature = projection(folder, root)
    if sorted(files) != sorted(tus):
        raise ValueError('export inventory mismatch')
    raw = [(a[:2],b[:2]) for a,b,k in edges if k=='CALL' and b[4]=='false' and a[0] in tus]
    result = dict(signature=signature, tus=len(files), lines=pin['lines'], edges=len(edges),
                  duplicate_calls=len(raw)-len(set(raw)), independent=False)
    if oracle:
        gold, _ = reference(oracle, tus, tus)
        if not gold:
            raise ValueError('empty reference')
        result['direct'] = metric(gold,set(raw))
    return result


def run(opts):
    root, out = opts.root, opts.out
    pin, env = inventory(root), machine(opts)
    out.mkdir(parents=True)
    write(out/'input.json',dict(**pin,machine=env))
    signatures = []
    for name, expected_hits in [('cold',0),('warm',len(pin['sources']))]:
        folder = out/name
        record = invoke(opts,root,folder,out/'cache')
        write(folder/'record.json',record)
        if inventory(root) != pin or machine(opts) != env:
            raise ValueError('input drift')
        if record['quality']['cache_hits'] != expected_hits:
            raise ValueError('unexpected cache reuse')
        result = summarize(root,folder,pin,opts.oracle)
        write(folder/'projection.json',result)
        signatures.append(result['signature'])
    if len(set(signatures)) != 1:
        raise ValueError('normalized output drift')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    for name in ('cli','extractor','root','out','oracle'):
        parser.add_argument('--'+name,type=lambda x: Path(x).resolve(), required=name!='oracle')
    run(parser.parse_args())

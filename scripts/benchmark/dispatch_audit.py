"""Account for every reported indirect site. This does not infer missing edges."""
import argparse
from collections import Counter, defaultdict
import csv
import hashlib
import json
from pathlib import Path
import subprocess

import scale
from panel import identify, load_list

KINDS = {'direct', 'virtual', 'dependent', 'parameter', 'static_storage',
         'local', 'member', 'index', 'expression'}


def references(lines):
    seen = set()
    tu = None
    kinds = defaultdict(Counter)
    for line in lines:
        parts = line.rstrip('\n').split('\t')
        if len(parts) == 2 and parts[0] == 'tu' and parts[1] and parts[1] not in seen:
            tu = parts[1]
            seen.add(tu)
        elif (tu and len(parts) == 4 and parts[0] == 'kind'
              and parts[3] in KINDS and int(parts[2]) >= 0):
            kinds[tu, parts[1], int(parts[2])][parts[3]] += 1
        else:
            raise ValueError('invalid or duplicate reference record')
    if not seen:
        raise ValueError('empty reference')
    return seen, kinds


def classify(kinds):
    candidates = kinds.keys() - {'direct'}
    if len(candidates) > 1:
        return 'ambiguous'
    return next(iter(candidates), 'unmatched')


def reconcile(sites, records, quality):
    inventory = {s['node']: s for s in sites}
    counts = {}
    remaining = {}
    for record in records:
        node = record['node']
        if type(node) is not int or node not in inventory:
            raise ValueError('unknown or repeated dispatch node')
        site = inventory.pop(node)
        if (type(record['resolved']) is not bool or type(record['offset']) is not int
                or type(record['length']) is not int
                or any(record[k] != site[k] for k in ('tu', 'file', 'offset', 'length', 'resolved'))):
            raise ValueError('dispatch location or state mismatch')
        kind = record['kind']
        key = site['tu'], site['file'], site['offset']
        available = remaining.setdefault(key, site['reference'].copy())
        if kind not in KINDS - {'direct'} or available[kind] <= 0:
            raise ValueError(f'unmatched dispatch kind {key} {kind}')
        available[kind] -= 1
        site['engine_kind'] = kind
        row = counts.setdefault(kind, dict(total=0, unresolved=0))
        row['total'] += 1
        row['unresolved'] += int(not record['resolved'])
    if inventory or counts != quality['dispatch_counts']:
        raise ValueError('incomplete dispatch inventory')
    return counts


def residuals(kinds, sites):
    remaining = {k: v.copy() for k, v in kinds.items() if v.keys() - {'direct'}}
    for site in sites:
        key = site['tu'], site['file'], site['offset']
        remaining[key][site['engine_kind']] -= 1
    return [dict(tu=tu, file=file, offset=offset, kind=kind, count=n)
            for (tu, file, offset), counts in sorted(remaining.items())
            for kind, n in sorted(counts.items()) if kind != 'direct' and n > 0]


def audit(graph, ref):
    quality = json.loads((graph/'analysis-quality.json').read_bytes())
    with ref.open() as stream:
        tus, kinds = references(stream)
    seen = set()
    tu = None
    covered = set()
    with (graph/'neo4j/edges_data.csv').open(newline='') as stream:
        for src, _, relation in csv.reader(stream):
            if relation == 'INDIRECT_CALL':
                covered.add(src)
    sites = []
    ignored = 0
    with (graph/'neo4j/nodes_data.csv').open(newline='') as stream:
        for node in csv.reader(stream):
            if node[1] == 'FILE':
                tu = node[6]
                if tu not in tus or tu in seen:
                    raise ValueError('unexpected or duplicate TU')
                seen.add(tu)
            if node[1] != 'CALL' or node[14] != 'DYNAMIC_DISPATCH':
                continue
            if node[3] == '__inline_asm__' and node[5] == 'ANY':
                ignored += 1
                continue
            if not tu:
                raise ValueError('call outside TU')
            key = tu, node[6], int(node[9])
            counts = kinds.get(key, Counter())
            sites.append(dict(tu=tu, file=node[6], offset=key[2], line=int(node[7]),
                              length=int(node[10])-key[2],
                              node=int(node[0]), kind=classify(counts), reference=counts,
                              dependent_result=node[5] == '<dependent type>',
                              resolved=node[0] in covered))
    missing = [s for s in sites if not s['resolved']]
    if (seen != tus or len(tus) != quality['tus'] or len(sites) != quality['indirect_sites']
            or len(missing) != quality['unresolved_indirect']
            or len({s['node'] for s in sites}) != len(sites)):
        raise ValueError('site inventory mismatch')
    breakdown = None
    if 'dispatch_counts' in quality:
        with (graph/'dispatch-sites.ndjson').open() as stream:
            breakdown = reconcile(sites, map(json.loads, stream), quality)
    return dict(sites=sites, excluded_asm=ignored, engine=breakdown,
                reference_only=residuals(kinds, sites) if breakdown is not None else None,
                unresolved=Counter(s['kind'] for s in missing),
                total=Counter(s['kind'] for s in sites))


def run(plan, panel, oracle, out):
    projects = load_list(plan)
    out.mkdir(parents=True)
    report = {}
    for name, spec in projects.items():
        root = Path(spec['root'])
        if identify(root, spec.get('included', [])) != spec['pin']:
            raise ValueError('checkout drift: '+name)
        target = out/name
        target.mkdir()
        ref = target/'dispatch.tsv'
        with ref.open('w') as stream:
            subprocess.run([oracle, root, '--dispatch-kinds'], stdout=stream, check=True, timeout=600)
        result = audit(panel/name/'graph', ref)
        if identify(root, spec.get('included', [])) != spec['pin']:
            raise ValueError('source changed during audit')
        scale.write(target/'sites.json', result.pop('sites'))
        extra = result.pop('reference_only')
        scale.write(target/'reference-only.json', extra)
        result['reference_only_count'] = None if extra is None else sum(r['count'] for r in extra)
        report[name] = dict(result, reference_sha256=hashlib.sha256(ref.read_bytes()).hexdigest())
    engine = None
    if all(r['engine'] is not None for r in report.values()):
        engine = {k:sum((Counter({name: c[k] for name,c in r['engine'].items()})
                         for r in report.values()), Counter()) for k in ('total','unresolved')}
    complete = engine is not None and all(r['reference_only_count'] == 0 for r in report.values())
    scale.write(out/'audit.json', dict(independent=False, inventory_matched=complete,
                                      projects=report, engine=engine,
                **{k:sum((r[k] for r in report.values()), Counter()) for k in ('total','unresolved')}))

    return complete


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    for arg in ('plan', 'panel', 'oracle', 'out'):
        parser.add_argument(arg, type=Path)
    raise SystemExit(0 if run(**vars(parser.parse_args())) else 2)

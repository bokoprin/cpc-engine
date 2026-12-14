"""Check template-instance references without reclassifying dependent sites."""
import argparse
import csv
import json
from collections import Counter
from pathlib import Path

from dispatch_audit import references


def check(graph, reference):
    with reference.open() as f:
        _, kinds = references(f)
    records = {}
    with (graph / 'dispatch-sites.ndjson').open() as f:
        for line in f:
            site = json.loads(line)
            if site['node'] in records:
                raise ValueError('duplicate site')
            records[site['node']] = site
    expected = {}
    origins = set()
    for key, site in records.items():
        if 'template_instances' not in site:
            continue
        ids = site['template_instances']
        if site['kind'] != 'dependent' or not isinstance(ids, list) or not ids:
            raise ValueError('invalid pattern')
        origins.add(key)
        for node in ids:
            if type(node) is not int or node in expected or node == key:
                raise ValueError('invalid or repeated instance')
            expected[node] = key
    covered = set()
    with (graph / 'neo4j/edges_data.csv').open(newline='') as f:
        for src, _, relation in csv.reader(f):
            if relation in ('CALL', 'INDIRECT_CALL'):
                covered.add(int(src))
    tu = None
    checked = set()
    counts = Counter()
    with (graph / 'neo4j/nodes_data.csv').open(newline='') as f:
        for row in csv.reader(f):
            if row[1] == 'FILE':
                tu = row[6]
            node = int(row[0])
            if node not in expected and node not in origins:
                continue
            site = records[expected.get(node, node)]
            key = tu, row[6], int(row[9])
            if (row[1] != 'CALL' or key != (site['tu'], site['file'], site['offset'])
                    or int(row[10]) - key[2] != site['length'] or node in checked):
                raise ValueError('template source location mismatch')
            checked.add(node)
            if node in origins:
                if row[14] != 'DYNAMIC_DISPATCH' or node in expected:
                    raise ValueError('invalid dependent call')
                kind = 'dependent'
            else:
                kind = records[node]['kind'] if node in records else 'direct'
                if (kind == 'dependent' or
                        (row[14] == 'DYNAMIC_DISPATCH') != (kind != 'direct')):
                    raise ValueError('unexpected instance kind')
                counts['with_target'] += int(node in covered)
            if kinds[key][kind] <= 0:
                raise ValueError(f'no matching reference for {key} {kind}')
            kinds[key][kind] -= 1
            counts[kind] += 1
    if checked != origins | expected.keys():
        raise ValueError('missing call node')
    return dict(patterns=len(origins), instances=len(expected), counts=dict(counts))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('graph', type=Path)
    parser.add_argument('reference', type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.graph, args.reference), indent=2))

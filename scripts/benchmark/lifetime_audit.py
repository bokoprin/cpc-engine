"""Audit unexpected site/definition pairs without rewriting the direct-call score."""
import json
import sys
from collections import Counter
from pathlib import Path


def audit(panel, refs):
    rows = []
    index, diff = ('scores.json', 'diff.json') if (panel / 'scores.json').exists() else (
        'results.json', 'differences.json')
    for project in sorted(json.loads((panel / index).read_text())):
        extra = json.loads((panel / project / diff).read_text())['extra']
        if not extra:
            continue
        kinds = {}
        for line in (refs / (project + '.tsv')).read_text().splitlines():
            a, x, b, y, kind = line.split('\t')
            kinds.setdefault((a, int(x), b, int(y)), set()).add(kind)
        for (a, x), (b, y) in extra:
            rows.append(dict(project=project, site=[a, x], target=[b, y],
                             evidence=sorted(kinds.get((a, x, b, y), ()))))
    counts = Counter(','.join(r['evidence']) or 'unconfirmed' for r in rows)
    return dict(counts=counts, total=len(rows), rows=rows)


if __name__ == '__main__':
    data = audit(Path(sys.argv[1]), Path(sys.argv[2]))
    print(json.dumps(data, indent=2))
    sys.exit(2 if not data['total'] or data['counts'].get('unconfirmed') else 0)

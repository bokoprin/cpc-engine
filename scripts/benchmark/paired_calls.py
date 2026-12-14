"""Score single-review direct-call probes, keeping missing callers out of TN."""
import argparse
from collections import Counter
import json
from pathlib import Path


def index(rows):
    by_id = {}
    for row in rows:
        key = row['id']
        if type(key) is not int or key < 1 or key in by_id:
            raise ValueError('invalid or duplicate id')
        by_id[key] = row
    if not by_id:
        raise ValueError('empty comparison')
    return by_id


def metric(pairs):
    counts = Counter((gold, found) for gold, found in pairs)
    tp, fp = counts[1, 1], counts[0, 1]
    fn, tn = counts[1, 0], counts[0, 0]
    return dict(tp=tp, fp=fp, fn=fn, tn=tn,
                precision=tp/(tp+fp) if tp+fp else None,
                recall=tp/(tp+fn) if tp+fn else None,
                f1=2*tp/(2*tp+fp+fn) if tp+fn else None)


def compare(labels, predictions):
    gold, rows = index(labels), index(predictions)
    if gold.keys() != rows.keys():
        raise ValueError('question inventory mismatch')
    for key, row in gold.items():
        if (type(row['answer']) is not int or row['answer'] not in (0, 1)
                or not isinstance(row['reason'], str) or not row['reason'].strip()):
            raise ValueError('incomplete review')
        for field in ('base', 'improved', 'joern', 'explicit_cpc', 'explicit_joern'):
            value = rows[key][field]
            if value is not None and (type(value) is not int or value not in (0, 1)):
                raise ValueError('invalid prediction')

    def score(field, keys):
        return metric((gold[k]['answer'], rows[k][field]) for k in keys)

    def paired(left, right):
        ids = [k for k in gold if rows[k][left] is not None and rows[k][right] is not None]
        return dict(common=len(ids), projects=len({rows[k]['name'] for k in ids}),
                    missing={f: [k for k in gold if rows[k][f] is None] for f in (left, right)},
                    cpc=score(left, ids), other=score(right, ids))

    return dict(profile='gemini-1', scope='direct-call-pilot', questions=len(gold),
                original=paired('base', 'joern'), explicit=paired('explicit_cpc', 'explicit_joern'),
                regression=paired('base', 'improved'))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('labels', type=Path)
    parser.add_argument('predictions', type=Path)
    args = parser.parse_args()
    print(json.dumps(compare(json.loads(args.labels.read_bytes()),
                             json.loads(args.predictions.read_bytes())), indent=2))

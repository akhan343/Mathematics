"""Report evidence for a dimension, or print a Lean proof for a listed case."""
import argparse
import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def evidence(rows, d):
    item = rows[d]
    print(f'd = {d}    {2*d} vectors    {item["status"]}')
    print('  Earlier sources:', item['prior_proof'] or item['prior_status'])
    if item['comparison_explicit']:
        print('  Construction:', item['comparison_explicit'])
    if item['lean']:
        print('  Lean:', item['principal_declaration'], 'via', item['lean_route'])
        if item['certificate']:
            print('  Checked input:', item['certificate'])
        while rows[d]['lean'] == 'further doubling':
            d //= 2
            print('  From', d, rows[d]['principal_declaration'], rows[d]['lean_route'])
            if rows[d]['certificate']:
                print('  Checked input:', rows[d]['certificate'])
    else:
        print('  Outside the finite Lean list.')
        while d % 2 == 0:
            d //= 2
            print('  By doubling from', d)
        record = rows[d]['external_record']
        if not record:
            raise ValueError(f'Missing external input at {d}')
        print('  External integer check:', record)
    path = ROOT / 'exact' / f'd{item["d"]}.json'
    if path.exists():
        print('  Explicit matrix:', path.relative_to(ROOT))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('dimensions', nargs='+', type=int)
    parser.add_argument('--lean', action='store_true',
                        help='print Lean code only when every requested dimension is in the finite list')
    args = parser.parse_args()
    with (ROOT / 'catalogue/final.csv').open() as stream:
        rows = {int(r['d']): r for r in csv.DictReader(stream)}
    for d in args.dimensions:
        if d not in rows:
            parser.error(f'{d} is outside the indexed range 2 to 8192')
        if args.lean and not rows[d]['lean']:
            parser.error(f'{d} is outside the finite Lean list')
    if args.lean:
        print('import FR09')
    for d in args.dimensions:
        if args.lean:
            print(f'\nexample : FR09.ExistsETF {d} :=\n'
                  f'  FR09.Census.included {d} (by decide) (by decide +kernel)')
        else:
            evidence(rows, d)


if __name__ == '__main__':
    main()

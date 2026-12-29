"""Join the comparison table, the checked designs, and both small-certificate formats."""
from collections import Counter
import argparse
import csv
from io import StringIO
import json
from pathlib import Path

here = Path(__file__).resolve().parent
root = here.parent

def join():
    with (here/'dimensions.csv').open() as f:
        base = {int(row["d"]):row for row in csv.DictReader(f)}
    with (here/'verified.csv').open() as f:
        algebra = {int(row["d"]):row["route"] for row in csv.DictReader(f)}
    orbit = {int(p.stem) for p in (root/'orbits').glob('[0-9]*.json')}
    orbit = {d for d in orbit if d <= 290}
    two = {int(p.stem):json.loads(p.read_text()) for p in (root/'pairs').glob('[0-9]*.json')}
    combined = set(algebra) | orbit | set(two)
    if len(combined)!=len(algebra)+len(orbit)+len(two) or len(combined)!=6751:
        raise ValueError("Unexpected number of disjoint dimensions")
    if not set(range(2,291))<=combined<=set(base) or len(base)!=8191:
        raise ValueError("Range error")
    extension={}
    for method in ('full', 'candidates'):
        for path in (root/'reduced'/method).glob('*.txt'):
            d=int(path.stem)
            if d in extension or int(path.read_text().split()[0])!=d:
                raise ValueError(path)
            extension[d]=str(path.relative_to(root))
    if set(extension)!={d for d in base if d>4096 and d%2 and d not in combined}:
        raise ValueError("Incomplete extension")
    raw=StringIO()
    out=csv.writer(raw,lineterminator='\n')
    out.writerow(['d','status','lean','lean_route','principal_declaration','certificate',
                  'external_record','comparison_proof','comparison_explicit','prior_status','prior_proof','prior_explicit'])
    counts=Counter()
    for d,r in sorted(base.items()):
        status=r['status']
        item,proof,data,kind='','','',''
        if d in algebra:
            kind='algebraic'
            item=algebra[d]
            proof='FR09.Census.verified'
            if not r['explicit']:
                raise ValueError(d)
        if d in orbit:
            kind='multiplier'
            proof=f'FR09.Orbit.etf{d}'
            data=f'orbits/{d}.json'
            item='cyclic multiplier certificate'
        if d in two:
            kind='two cores'
            p,q=4*two[d]['m']+3,4*two[d]['n']+3
            if p*q!=d or r['proof'] or status!='unclassified':
                raise ValueError(d)
            proof=f'FR09.Two.etf{d}'
            data=f'pairs/{d}.json'
            item=f'two skew cores ({p},{q})'
            status='computer-assisted'
        external=extension.get(d,'')
        if r['grid_file']:
            if external:
                raise ValueError(d)
            external='computation/data/'+r['grid_file']+'#L'+r['grid_line']
        if status=='unclassified':
            if d not in extension:
                raise ValueError(d)
            status='computer-assisted'
        counts[status]+=1
        if kind:
            counts['kernel']+=1
        out.writerow([d,status,kind,item,proof,data,external,r['proof'],r['explicit'],r['prior_status'],
                      r['prior_proof'],r['prior_explicit']])
    print(dict(counts))
    return raw.getvalue()

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    path=here/'coverage.csv'
    text=join()
    if args.check:
        if path.read_text()!=text:
            raise SystemExit('Recompute catalogue/coverage.csv')
    else:
        path.write_text(text)

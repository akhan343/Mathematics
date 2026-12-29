"""Bounded table of sufficient identifiability ranges, separate from the rank check."""
import argparse
from math import prod
from pathlib import Path
from collections import Counter
from census import products, width, excluded

def cov(s,r):
    # Chiantini–Ottaviani–Vannieuwenhoven, arXiv:1403.4157, Thm 1.1.
    # Use only the explicit sufficient direction. Exceptions are undecided here.
    if prod(s)>15000 or r*width(s)>=prod(s): return False
    if excluded(s,r): return False
    if (s,r) in {((4,4,4),6), ((3,6,6),8), ((2,2,2,2,2),5)}: return False
    b=prod(s[:-1])-sum(q-1 for q in s[:-1])
    return not (s[-1]>b and r>=b)

def focus(s,r):
    # Conservative subset of triples where the simple prior tests fail.
    if len(s)!=3 or s[0]<4 or r<=25 or prod(s)<=512 or not cov(s,r): return False
    if 3*(r-s[-1])<=r-2: return False
    red=tuple(q-2 for q in s)
    if (r-2)*width(red)<=prod(red): return False
    # Every immediate smaller format is dimensionally impossible.
    if any(prod(s)//q*(q-1)>=r*(width(s)-1) for q in s): return False
    if (2*width(s)-1)**2<prod(s): return False
    return True

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--table',type=Path,default=Path('classification.tsv'))
    counts=Counter()
    with parser.parse_args().table.open('w') as out:
        print('dims','first_rank','last_rank','COV_confirmed','not_classified','focus',sep='\t',file=out)
        for s in sorted(products(1024),key=lambda x:(prod(x),x)):
            upper=prod(s)//width(s)
            if excluded(s,upper): upper-=1
            if upper<=s[-1]: continue
            ranks=range(s[-1]+1,upper+1)
            yes=[r for r in ranks if cov(s,r)]
            rem=[r for r in ranks if not cov(s,r)]
            sharp=[r for r in ranks if focus(s,r)]
            counts['formats']+=1
            counts['pairs']+=len(ranks)
            counts['COV']+=len(yes)
            counts['unclassified']+=len(rem)
            counts['focus']+=len(sharp)
            counts['above_old_caps_COV']+=sum(r>25 and prod(s)>512 for r in yes)
            fmt=lambda v:','.join(map(str,v)) if v else '-'
            print('x'.join(map(str,s)),ranks.start,upper,fmt(yes),fmt(rem),fmt(sharp),sep='\t',file=out)
    print(dict(counts))
if __name__=='__main__': main()

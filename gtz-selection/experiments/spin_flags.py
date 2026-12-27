"""Exact certificate for the shifted quadratic at 31/33."""
import argparse
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import spin

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true',help='regenerate the three Lean coefficient files')
    write=parser.parse_args().write
    P=spin.source(spin.Q(31,33),spin.Q(1))[0]
    G=[[spin.grid(p)[1] for p in P]]
    tree,count=spin.group(G,0,0)
    total=spin.verify_grid(tree,G[0],G[0])
    print(f'Quadratic case: {count[0]} boxes, {total} positive coefficients')
    table=(spin.gen_packet(0,P).replace('Start','FlagTable')
        .replace('9/10','31/33').replace(' 0 0 x y',' 0 ((x-y)^3) x y'))
    maps=(spin.maps([tree]).replace('SpinGridHigh/Low','SpinFlagGrid')
        .replace('RA18.Fourth.Spin.Box\nopen Bern','RA18.Fourth.Spin.Flag\nopen Bern Box')
        .replace('end RA18.Fourth.Spin.Box','end RA18.Fourth.Spin.Flag'))
    grid=(spin.theorem(0,2,tree).replace('RA18.SpinMaps','RA18.SpinFlagMaps')
        .replace('public import RA18.SpinHigh\n','').replace('Start','FlagTable').replace('High','FlagTable')
        .replace('RA18.Fourth.Spin\n','RA18.Fourth.Spin.Flag\n'))
    for name,code in [('Table',table),('Maps',maps),('Grid',grid)]:
        code=code.replace('experiments/spin.py','experiments/spin_flags.py')
        path=spin.ROOT/('SpinFlag'+name+'.lean')
        if write:path.write_text(code)
        if path.read_text()!=code:raise ValueError(f'Lean source mismatch in {name}')
    print('All three generated Lean files match.')

if __name__=='__main__':main()


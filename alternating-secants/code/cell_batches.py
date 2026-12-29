"""Regenerate cubic cells or check their Lean modules sequentially.

One independent witness is used per distinct tuple of 13 integers.
The second trace family shares cells with the first one.
"""
import argparse, os, subprocess, sys, time
from pathlib import Path
G=Path("certificates/graphs")
L=Path("lean/TR31")
D=Path("certificates/cubic")

def rows(s):
    values = [tuple(map(int,r.split())) for r in (G/f'jobs{s}.txt').read_text().splitlines()]
    if values!=sorted(set(values)) or any(len(t)!=13 or min(t)<0 for t in values):
        raise ValueError("Malformed cell inventory")
    return values

def unique(s):
    src=rows(s)
    if s>=9:
        old=set(rows(s-5))
        return [t for t in src if t not in old]
    return src

def batch(s,args):
    group=f'Residue{s}'
    dest=L/group
    data=unique(s)
    table=Path(f'build/new{s}.txt')
    table.parent.mkdir(exist_ok=True)
    table.write_text(''.join(' '.join(map(str,t))+'\n' for t in data))
    print(group,len(data),'new cells',flush=True)
    if args.discover:
        D.mkdir(parents=True,exist_ok=True)
        with table.open() as st,Path(f'logs/cells{s}-discovery.log').open('w') as log:
            subprocess.run(['build/cubic-cells',D],stdin=st,stdout=log,check=True)
    if args.emit:
        subprocess.run([sys.executable,'code/cubic_words.py','--jobs',table,
                        '--input',D,'--out',dest,'--batch-size','13'],check=True)
    if args.build:
        for i in range((len(data)+12)//13):
            name=f'TR31.{group}.CubeCells{i:04d}'
            start=time.monotonic()
            env = dict(os.environ,LEAN_NUM_THREADS="1")
            subprocess.run(['lake','build',name],env=env,check=True)
            print(name,'elapsed',round(time.monotonic()-start,2),flush=True)
    if args.verify:
        files=[D/('cc-'+'-'.join(map(str,t))+'.txt') for t in data]
        result=subprocess.run([args.verify,*files],capture_output=True,text=True)
        if result.returncode:raise ValueError(result.stderr)
        lines=result.stdout.splitlines()
        if len(lines)!=len(files):raise ValueError("Incorrect number of results")
        for path,line,t in zip(files,lines,data):
            k,r,h,z,f,u,a,b,c,d,e,v,w=t
            a0,f0,*meta=line.split()
            md=dict(token.split('=') for token in meta)
            n=k+r+h+z
            vector=[f,0,u,0, a,b,0,c, d,0,e,0, v,0,w,0, 0,0,0,0]
            from math import comb
            nr=k*r*h if h else k*r*(2*z+k+r-2)//2 if r else comb(n,3)-comb(z,3)
            nc=f*(3*n-8)+u*(2*n+k-6)+k*(3*a+b+2*c)+r*(3*d+2*e)+h*(3*v+2*w)
            if (a0!="OK" or f0!=str(path) or int(md['p'])!=3 or int(md['n'])!=n or
                list(map(int,md['h'].split(',')))!=[k,r,h,0] or
                list(map(int,md['groups'].split(',')))!=vector or
                int(md['rows'])!=nr or int(md['bound'])!=nc or
                int(md['order'])!=min(nr,nc) or not 0<int(md['det'])<251):
                raise ValueError(path)
        print(result.stdout,end='')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('groups',nargs='+',type=int)
    p.add_argument('--discover',action="store_true")
    p.add_argument('--emit',action="store_true")
    p.add_argument('--build',action="store_true")
    p.add_argument('--verify',type=Path)
    args=p.parse_args()
    for group in args.groups:batch(group,args)

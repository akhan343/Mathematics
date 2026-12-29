"""Reconstruct terminal orbit matrices and generate seed + row certificates."""
from make import *
from subprocess import Popen,PIPE
import argparse
D=Path('certificates/orbits')

def key(S):
    a,b=S[:2]
    gs=[dual(a+b,g) if a>b else g for g,t in blocks(S) for _ in range(t)]
    return min(a,b),a+b,tuple(sorted(gs))

def inventory():
    leaves={}
    for file in D.glob('*_*_*.json'):
        text=file.read_text()
        if '"num"' not in text and '"fail"' not in text and '"direct"' not in text:continue
        p,n,s=map(int,file.stem.split('_'))
        d,x,y=json.loads(text)
        a,b=initial(p,n,s,d)
        here={}
        log(a,x,here)
        log(b,y,here)
        for S in here:leaves.setdefault(key(S),set()).add(file.stem)
    return leaves

def request(K):
    a,n,groups=K
    return ' '.join(map(str,[a,n,len(groups)]+[i for g in groups for i in (len(g),*g)]))+'\n'

def generate(exe):
    leaves=inventory()
    print('leaves',len(leaves),flush=True)
    proc=Popen([exe],stdin=PIPE,stdout=PIPE,text=True)
    miss=0
    with (D/'minors.txt').open('w') as out:
        for i,K in enumerate(sorted(leaves)):
            proc.stdin.write(request(K));proc.stdin.flush()
            reply=proc.stdout.readline()
            if not reply:raise RuntimeError((i,proc.poll()))
            out.write(reply)
            a,n,G=K
            if reply.startswith('0 '):
                print('deficient',i,a,n,len(G),sum(map(len,G)),reply.strip(),sorted(leaves[K])[:4],flush=True)
                miss+=1
            if i%100==99:print(i+1,'done',flush=True)
    proc.stdin.close()
    if proc.wait():raise RuntimeError("discovery failed")
    print('unproved',miss,flush=True)

if __name__=='__main__':
    generate(sys.argv[1])


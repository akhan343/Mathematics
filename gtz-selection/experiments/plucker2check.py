"""Check the full twelve-contact reduction after the rank-one exclusion.

Run python3 -IB experiments/plucker2check.py, optionally with -j 2.
Untrusted choices in plucker2hints.py only determine which exact inequalities
to verify. The optional --search flag rediscovers choices by exhaustive tests.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from plucker2twelve import batch_cases,enc,pairs
from plucker2proof import add,check,collect,components,fourier,mul,PENTA,HEXA
from plucker2cells import cell_test
from plucker2hints import PICKS
from dualstress_uncovered import audit
from dualstress_four import audit_dim4


def sign_polynomials(A):
    n,G,form=components(A)
    X=[add((4,form(w))) for w in PENTA]
    U=[form(w) for w in HEXA]
    S=add(*[(1,x) for x in X])
    B=[add((1,S),(-4,x),(-4,h)) for x,h in zip(X,U)]
    terms=[(-4,X[5]),(-8,U[5])]
    for j in range(5):
        g=G[pairs.index((j,5))]
        terms.append((1,mul(X[j],mul(g,g,n),n)))
    return n,X+B+[collect(add(*terms),n)]


def sign_test(polys,n,vs,k,sign):
    check(0<=k<len(polys),"polynomial index")
    return cell_test(add((sign,polys[k])),n,vs)


def verify(item):
    idx,A,vs,search=item
    if not search and idx in PICKS:
        n,bank=sign_polynomials(A)
        i,j=PICKS[idx]
        p=sign_test(bank,n,vs,i,1)
        q=sign_test(bank,n,vs,j,-1)
        check(min(p,q)>=0,("sign test",idx,i,j,p,q))
        return "sign",p+q,(i,j)
    mode,n,D=fourier(A)
    if not D:return mode,0,()
    if search:
        m,bank=sign_polynomials(A)
        found=[]
        for s in (1,-1):
            for k in sorted(range(len(bank)),key=lambda i:len(bank[i])):
                try:cnt=sign_test(bank,m,vs,k,s)
                except ArithmeticError:continue
                if cnt>=0:
                    found.append((k,cnt))
                    break
        if len(found)==2:
            return "sign",sum(c for _,c in found),tuple(i for i,_ in found)
    cnt=cell_test(D,n,vs)
    check(cnt>=0,("gap test",idx))
    return "gap bound",cnt,()


def jobs(cases,search):
    sizes=Counter(c[2] for c in cases)
    reps={e:f for f in sizes for e in enc.orbit(f)}
    for i,case in enumerate(cases):
        _,_,F,_,_,A,vs,_=case
        if len(vs[0])==4:continue
        dual=sum(1<<(19-j) for j in enc.bits(F))
        target=reps.get(dual)
        if target is not None and (sizes[F],F)<=(sizes[target],target):
            yield i,A,vs,search


def run(args):
    bytype=Counter()
    cases,unused=batch_cases(bytype)
    check(len(cases)==1154 and len(unused)==19,"cell enumeration")
    print("Systems and cells",dict(bytype),flush=True)
    for label,items,fn in [
            ("Unused pair",unused,audit),
            ("Four free variables",[c for c in cases if len(c[6][0])==4],audit_dim4)]:
        modes=Counter()
        total=0
        for x in items:
            mode,count=fn(x)
            modes[mode]+=1
            total+=count
        print(label,len(items),dict(modes),"terminal tests",total,flush=True)
    pending=list(jobs(cases,args.search))
    print("Lower dimensions after complementary selection",len(pending),flush=True)
    counts=Counter()
    total=0
    def process(result):
        nonlocal total
        for (idx,_,_,_),(name,count,choices) in zip(pending,result):
            if args.search and choices:print(idx,choices,flush=True)
            counts[name]+=1
            total+=count
    if args.j==1:process(map(verify,pending))
    else:
        with ProcessPoolExecutor(max_workers=args.j) as workers:
            process(workers.map(verify,pending))
    check(sum(counts.values())==len(pending),"pending jobs")
    print("Verified",dict(counts),"terminal half-interval tests",total)
    print("All twelve-contact cells discharged.")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-j",type=int,default=1,help="number of worker processes")
    parser.add_argument("--search",action="store_true",help="ignore hints and try exact tests")
    run(parser.parse_args())


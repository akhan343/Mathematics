"""Restrict search_sos to elementary abelian sign symmetries."""
import argparse
from pathlib import Path
import numpy as np
from search_sos import Problem


class BlockProblem(Problem):
    def __init__(self, labels, m, dedicated=0):
        super().__init__(len(labels),m)
        g = np.array(labels,dtype=int)
        i,j = np.triu_indices(self.d, 1)
        self.slab = np.r_[np.zeros(self.d,dtype=int),g[i]^g[j]]
        self.alab = g[i]^g[j]
        self.mask = self.alab[:,None]==self.alab[None,:]
        if dedicated:
            for a in set(self.alab):
                idx = np.flatnonzero(self.alab==a)
                self.mask[:,idx[dedicated:]] = False

    def counts(self,X):
        B = X @ X.T
        T = self.curvature(B)
        hv = []
        tv = []
        for a in sorted(set(self.slab)):
            i = self.alab==a
            j = self.slab==a
            hv.append(int(np.sum(np.linalg.eigvalsh(B[i][:,i])>1e-6)))
            tv.append(int(np.sum(np.linalg.eigvalsh(T[j][:,j])<0)))
        return hv,tv

    def obj(self,X,tau):
        f,g = super().obj(X,tau)
        return f,g*self.mask.ravel()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--labels", type=str, default="0011223")
    p.add_argument("--m", type=int, default=12)
    p.add_argument("--rounds", type=int, default=32)
    p.add_argument("--steps", type=int, default=160)
    p.add_argument("--seed", type=int, default=93692)
    p.add_argument("--rank", type=int, default=0)
    p.add_argument("--out", type=Path)
    p.add_argument("--early", type=float, default=1)
    args = p.parse_args()
    prob = BlockProblem([int(x,16) for x in args.labels], args.m, args.rank)
    rng = np.random.default_rng(args.seed)
    best = -np.inf
    print("labels m seed rounds steps rank",args.labels,args.m,args.seed,args.rounds,args.steps,args.rank)
    for i in range(args.rounds):
        X = prob.search(rng.standard_normal(prob.mask.shape)*prob.mask,args.steps)
        t = prob.value(X)
        print(i,"target",format(t[args.m],".9g"),*prob.counts(X),flush=True)
        if t[args.m] > best:
            best = t[args.m]
            if args.out:
                np.save(args.out,X)
        if best > args.early:
            break
    print("best",best)


if __name__=="__main__":
    main()

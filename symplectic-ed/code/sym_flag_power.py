"""Lift pure powers to quartic relations by transposing commutations.

Uses multiplication tables only to *find* the witnesses. The exported
quartic relations and the resulting polynomial sums can be checked
without knowing the intermediate multiplication tables.
"""
import argparse
from pathlib import Path
import numpy as np
from flint import nmod_mat

from sym_flag_solve import P, TAGS, cat, pivots, require

ACTIVE = tuple(range(1,9))+(16,24)


def mul(a,b):
    # During the backward sweep signed coefficients can be sums of residues.
    # Bound the scalar products before conversion to binary64.
    def bound(x):
        return max(abs(int(x.min(initial=0))), abs(int(x.max(initial=0))))
    require(a.shape[-1] * bound(a) * bound(b) < 2**53, 'integer precision')
    return (a.astype(float) @ b.astype(float)).astype(np.int64) % P


class Start:
    def __init__(self, path):
        with open(path,'rb') as f:
            tags = np.fromfile(f, np.int32, 33)
            require(list(tags[:32]) == TAGS, 'grades')

            def basis():
                n = int(np.fromfile(f,np.int32,1)[0])
                return np.fromfile(f,np.int32,n*4).reshape(-1,4)

            u, v = basis(), basis()
            require(len(v)==1277 and not np.any(v[:,0]), 'quartic basis')
            self.prevhead = u[:430,1]-1
            self.base = list(zip(v[:,1]-1,v[:,2]))
            require(max(a for a,b in self.base)<4 and max(b for a,b in self.base)<430,
                    'degree-four links')
            self.tab = np.empty((10,430,1277),dtype=np.uint16)
            for i in range(33):
                n = int(np.count_nonzero(u[:,0] == tags[i]))
                data = np.fromfile(f,np.uint16,n*len(v)).reshape(n,len(v))
                if i in ACTIVE:
                    self.tab[ACTIVE.index(i)] = data
            require(not f.read(1),'fourth checkpoint')
        self.check()

    def check(self):
        if self.base:
            i,j = np.array(self.base).T
            require(np.array_equal(self.tab[i,j], np.eye(len(i))), 'selected units')


class Level(Start):
    def __init__(self, prev, d):
        self.prev = prev
        self.n = n = 10 if d == 5 else 4
        self.d = d
        self.prevhead, self.tail = np.array(prev.base).T
        require(max(self.prevhead)<n, 'outside index')
        self.canon = [(i,k) for i in reversed(range(n)) for k,j in
                      enumerate(self.prevhead) if i<=j]
        # Store the reduction to canonical columns before imposing commutations.
        a,b = np.asarray(self.canon).T
        self.pre = np.zeros((n,len(prev.base),len(a)),dtype=np.uint16)
        self.pre[a,b] = np.eye(len(a),dtype=np.uint16)
        self.moves = []
        for j in range(n):
            u = np.flatnonzero(self.prevhead==j)
            if not len(u):
                continue
            for i in range(j+1,n):
                self.moves.append((i,j,u,self.tail[u]))
                self.pre[i,u] = mul(prev.tab[i,self.tail[u]],self.pre[j])
        candidates, rows = [], []
        retained = set(prev.base)
        for j in reversed(range(n)):
            ids = [l for l,h in enumerate(prev.prevhead)
                   if j<=h and (j,l) not in retained]
            if not ids:
                continue
            for i in range(j+1,n):
                rows.append((mul(prev.tab[i,ids],self.pre[j]) -
                             mul(prev.tab[j,ids],self.pre[i])) % P)
                candidates.extend((j,i,l) for l in ids)
        matrix = np.concatenate(rows)
        r = nmod_mat(matrix.tolist(),P)
        self.piv = pivots(r)
        del r
        idx = pivots(nmod_mat(matrix[:,self.piv].T.tolist(),P))
        self.inv = np.array(nmod_mat(matrix[idx][:,self.piv].tolist(),P).inv().tolist(),
                            dtype=np.int64)
        self.jobs = np.array([candidates[i] for i in idx]).T
        free = sorted(set(range(len(a)))-set(self.piv))
        self.base = [self.canon[k] for k in free]
        norm = np.eye(len(a),dtype=np.int64)[:,free]
        if len(free):
            norm[self.piv] = (-mul(self.inv,matrix[idx][:,free])) % P
        self.tab = mul(self.pre[:4],norm).astype(np.uint16)
        self.check()
        print('projected',d,'rows',len(candidates),'rank',len(idx),'left',len(free),flush=True)

    def backward(self, src):
        # The input is a collection of relations among outside variables
        # times current words. Give every relation a monomial label.
        prev = self.prev
        ni, z, w = self.pre.shape
        k = len(prev.prevhead)
        roots = sorted({cat(v,(i,)) for v in src for i in range(ni)})
        out = {v:np.zeros((ni,k),dtype=np.int64) for v in roots}
        batches = list(src)
        for off in range(0,len(src),16):
            words = batches[off:off+16]
            m = len(words)
            x = np.zeros((m,ni,z),dtype=np.int64)
            for a,v in enumerate(words):
                x[a,:len(src[v])] = src[v] % P
            proj = np.zeros((m,w),dtype=np.int64)
            for i in range(ni):
                proj += mul(x[:,i],self.pre[i])
            coeff = mul(proj[:,self.piv] % P,self.inv)
            # A skew array stores the two signed pieces of every commutation.
            skew = np.zeros((m,ni,ni,k),dtype=np.int64)
            j,i,l = self.jobs
            skew[:,j,i,l] = coeff
            skew[:,i,j,l] = -coeff
            y = x.copy()
            for j in range(ni):
                y -= mul(skew[:,:,j],prev.tab[j])
            for i,j,u,tail in reversed(self.moves):
                val = y[:,i,u] % P
                y[:,i,u] = 0
                y[:,j] += mul(val,prev.tab[i,tail])
                skew[:,i,j,tail] += val
                skew[:,j,i,tail] -= val
            require(not np.any(y%P),'unresolved slot')
            for b,v in enumerate(words):
                for i in range(ni):
                    dst = out[cat(v,(i,))]
                    dst[self.prevhead,self.tail] += x[b,i]
                    dst -= skew[b,i]
        return {w:t%P for w,t in out.items() if np.any(t%P)}


def verify_sum(out, target):
    result = {}
    for w,row in out.items():
        for i,t in enumerate(row):
            key = cat(w,(i,))
            if key not in result:
                result[key] = np.zeros(430,dtype=np.int64)
            result[key] += t
    if target:
        # The second power is computed modulo X_1.
        result = {w:v for w,v in result.items() if 0 not in w}
    result[(target,)*(1+len(next(iter(out))))][429 if target==0 else 350] -= 1
    require(not any(np.any(v%P) for v in result.values()), 'telescoping sum')


def descend(levels, d, target):
    last = levels[d]
    x = np.zeros((4,len(last.prev.base)),dtype=np.int64)
    k = 429 if not target else 350
    for n in range(4,d):
        k = levels[n].base.index((target,k))
    x[target,k] = 1
    if target:
        for j,(h,t) in enumerate(last.base):
            require(h==0, 'degree seven prefixes')
            x[0,t] -= int(last.tab[target,k,j])
    out = {():x}
    for n in reversed(range(5,d+1)):
        out = levels[n].backward(out)
        if target:
            out = {w:t for w,t in out.items() if 0 not in w}
    verify_sum(out,target)
    return out


def export(folder,label):
    levels = {4:Start(folder/(label+'.4'))}
    for d in range(5,14):
        levels[d] = Level(levels[d-1], d)
    for d,target in ((7,1),(13,0)):
        out = descend(levels,d,target)
        print(label,'pure power',d,len(out),'quartics',flush=True)
        np.savez_compressed(folder/(label+str(d)+'edge.npz'),
                            words=np.array(list(out)),coeff=np.array(list(out.values()),dtype=np.uint16))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory',type=Path)
    parser.add_argument('--test',choices=('nil','polar'))
    args=parser.parse_args()
    for label in ([args.test] if args.test else ['nil','polar']):
        export(args.directory,label)

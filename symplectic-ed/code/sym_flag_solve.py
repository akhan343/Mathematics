"""Compute polynomial witnesses for pure powers at the marked chart.

The reduction projects one degree at a time. A backward pass expresses
each requested target in *original* multiples of the checked quadratic
relations. Only the final witnesses need to be verified in Lean.
"""
import argparse
from collections import defaultdict
from functools import reduce
from itertools import combinations_with_replacement
from operator import xor
from pathlib import Path

import numpy as np
from flint import nmod_mat

from sym_block_match import ROOT, read_table, P, require

TAGS = [0]*8 + [0, 16, 8, 24, 2, 18, 10, 26]*3
GRADES = sorted(set(TAGS))


def grade(w):
    return reduce(xor, (TAGS[i] for i in w), 0)


def positions(words):
    return {w:i for i, w in enumerate(words)}


def cat(w, v):
    return tuple(sorted(w+v))


def bygrade(low, d):
    g = {a: [] for a in GRADES}
    for w in combinations_with_replacement(range(low, 32), d):
        g[grade(w)].append(w)
    return g


def quadratic(low, test):
    data = (ROOT / 'SymBoundaryData.lean').read_text()
    cols = [divmod(x, 32) for x in read_table(data, 'cols', 528)]
    rem = read_table(data, 'rem'+str(test), 128)
    result = {}
    for a in GRADES:
        js = [j for j, w in enumerate(cols) if w[0] >= low and grade(w) == a]
        piv = [j for j in js if j < 128]
        coeff = [[int(i == j) if j < 128 else (rem[i] >> (10*(j-128))) % 1024
                  for j in js] for i in piv]
        result[a] = ([cols[j] for j in js], piv, np.array(coeff, dtype=np.int64))
    return result


def pivots(m):
    r, n = m.rref()
    return [next(k for k in range(m.ncols()) if r[i,k]) for i in range(n)]


def choose(data):
    # Zero rows arise when an older relation already eliminates the product.
    ids = np.flatnonzero(np.any(data, axis=1))
    if not len(ids):
        return []
    a = nmod_mat(data[ids].T.tolist(), P)
    return list(map(int, ids[pivots(a)]))


class Piece:
    """One character at one degree. Index all monomials in increasing order."""

    def __init__(self, calc, d, g):
        self.calc, self.d, self.g = calc, d, g
        self.words = calc.words[d][g]
        self.idx = positions(self.words)
        if d == 1:
            self.standard = self.words
            self.norm = np.eye(len(self.words), dtype=np.uint16)
            return
        self.steps = []
        self.project()
        self.eliminate()

    def project(self):
        # A canonical word is a variable times a standard suffix. In a
        # noncanonical word reduce the suffix first. When it produces
        # another noncanonical word, the first variable strictly decreases.
        calc, g, d = self.calc, self.g, self.d
        self.canon = [w for w in reversed(self.words) if
                      w[1:] in calc.parts[d-1, g^TAGS[w[0]]].keep]
        ids = [self.idx[w] for w in self.canon]
        self.pre = np.zeros((len(self.words), len(ids)), dtype=np.uint16)
        self.pre[ids] = np.eye(len(ids), dtype=np.uint16)
        for i in range(calc.low, 32):
            prev = calc.parts[d-1, g^TAGS[i]]
            dst = [self.idx[(i,)+w] for w in prev.words if w[0]>=i and w not in prev.keep]
            if not dst:
                continue
            tail = [prev.idx[self.words[j][1:]] for j in dst]
            new = [self.idx[cat((i,), w)] for w in prev.standard]
            self.pre[dst] = calc.mul(prev.norm[tail], self.pre[new])
            self.steps.append((i,prev,dst,tail,new))

    def rows(self):
        # The matrix contains only the projected quadratic multiples.
        for a in GRADES:
            pairs, piv, coeff = self.calc.q[a]
            factors = self.calc.words[self.d-2][a^self.g]
            for off in range(0,len(factors),96):
                sub = factors[off:off+96]
                indices = np.array([[self.idx[cat(w,b)] for b in pairs] for w in sub])
                m = self.calc.mul(coeff, self.pre[indices])
                yield [(w,a,t,indices[j]) for j,w in enumerate(sub)
                       for t in range(len(piv))], m.reshape(-1,len(self.canon))

    def eliminate(self):
        n = len(self.canon)
        data = np.empty((0,n), dtype=np.uint16)
        jobs = []
        for new, m in self.rows():
            jobs.extend(new)
            data = np.concatenate((data,m))
            if len(jobs) > max(4*n, 6000):
                ids = choose(data)
                data, jobs = data[ids], [jobs[i] for i in ids]
                if len(jobs) == n:
                    break
        ids = choose(data)
        self.jobs = [jobs[i] for i in ids]
        if len(ids):
            a = nmod_mat(data[ids].tolist(), P)
            self.piv = pivots(a)
            self.inv = np.array(nmod_mat(data[ids][:,self.piv].tolist(), P).inv().tolist(),
                                dtype=np.int64)
        else:
            self.piv, self.inv = [], np.zeros((0,0),dtype=np.int64)
        free = sorted(set(range(n))-set(self.piv))
        self.standard = [self.canon[k] for k in free]
        normal = np.eye(n,dtype=np.int64)[:,free]
        if len(self.piv) and free:
            normal[self.piv] = (-self.inv @ data[ids][:, free]) % P
        self.norm = self.calc.mul(self.pre,normal)
        print(self.d, self.g, len(self.words), n, len(self.piv), len(free), flush=True)

    def solve(self, q):
        # q equals the returned remainder plus the returned combination
        # of the original quadratic multiples, over F_1009.
        out = defaultdict(lambda: np.zeros((96,len(q)),dtype=np.int64))
        if self.d == 1:
            return q, out
        rem = (q @ self.norm) % P
        wts = (q @ self.pre[:,self.piv] % P @ self.inv) % P
        res = q.copy()
        for (w,a,t,idx), c in zip(self.jobs,wts.T):
            _, piv, coeff = self.calc.q[a]
            out[w][piv[t]-32] += c
            res[:,idx] -= np.outer(c,coeff[t])
        for i,prev,dst,tail,new in reversed(self.steps):
            if not np.any(res[:,dst] % P):
                continue
            u = np.zeros((len(q),len(prev.words)),dtype=np.int64)
            u[:,tail] = res[:,dst] % P
            res[:,dst] = 0
            reduced, old = prev.solve(u)
            res[:,new] += reduced
            for w,v in old.items():
                out[cat((i,),w)] += v
        res[:,[self.idx[w] for w in self.standard]] -= rem
        require(not np.any(res % P), 'reverse solve')
        return rem, out


class Calculation:
    def __init__(self, test, low, d):
        self.low = low
        self.q = quadratic(low, test)
        self.words = []
        self.parts = {}
        for n in range(d+1):
            self.words.append(bygrade(low,n))
            if n > 0:
                for a in (GRADES if n < d else [0]):
                    part = Piece(self,n,a)
                    part.keep = set(part.standard)
                    self.parts[n,a] = part

    @staticmethod
    def mul(a,b):
        # Every product sum is a nonnegative integer below 2^53.
        require(a.shape[-1]*P**2 < 2**53, 'BLAS bound')
        return ((a.astype(float) @ b.astype(float)).astype(np.int64) % P).astype(np.uint16)

    def powers(self, d, count):
        top = self.parts[d,0]
        target = np.zeros((count,len(top.words)),dtype=np.int64)
        for t in range(count):
            target[t,top.idx[(self.low+t,)*d]] = 1
        rem, out = top.solve(target)
        require(not np.any(rem), 'target outside projected span')
        words = list(combinations_with_replacement(range(self.low,32),d-2))
        weights = np.array([out[w] % P for w in words],dtype=np.int64)
        # Independent coefficient expansion in the full monomial space.
        check = np.zeros_like(target)
        for w,u in zip(words, weights):
            pairs,piv,coeff = self.q[grade(w)]
            ids = [top.idx[cat(w,b)] for b in pairs]
            check[:,ids] += u[np.array(piv)-32].T @ coeff
        require(not np.any((check-target)%P), 'quadratic membership')
        return np.array(words),weights


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--test', type=int, choices=(0,1))
    args = parser.parse_args()
    args.directory.mkdir(parents=True,exist_ok=True)
    for t in ([0,1] if args.test is None else [args.test]):
        calc = Calculation(t,3,5)
        words, weights = calc.powers(5,2)
        path = args.directory / ('polar5.npz' if t else 'nil5.npz')
        np.savez_compressed(path,words=words,weights=weights)
        print(path, weights.shape, np.count_nonzero(weights))
        del calc

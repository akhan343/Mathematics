"""Find sparse binary specializations and generate TR31.Binary orbit leaves.

All proposed matrices and left inverses are independently checked by the Lean
kernel. Search failure rejects a proposal and has no geometric significance.
"""

from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from random import Random

from orbit_audit import routes


def bits(x):
    """Individual set bits in increasing order."""
    while x:
        y = x & -x
        yield y
        x -= y


@lru_cache(None)
def index(p, n):
    masks = [1 << i for i in range(n)]
    return {sum(b): i for i, b in enumerate(combinations(masks, p))}


def column(a, y, g, order):
    if not a:
        return 1 << order[y]
    i = a & -a
    z = 0
    for j in bits(g[i] & ~y):
        z ^= column(a-i, y+j, g, order)
    return z


def matrix(block, n, rng, weights):
    # Move coordinates of high frequency by adding up to two of the others.
    count = Counter(i for a in block for i in bits(a))
    coords = [1 << i for i in range(n)]
    heavy = [i for i, k in count.items() if k > 1]
    if len(heavy) == n:
        heavy = [i for i, k in count.items() if 2*k > n]
    rng.shuffle(coords)
    order = heavy + [i for i in count if i not in heavy]
    others = coords[len(heavy):]
    g = {}
    for i, j in zip(order, coords):
        if i in heavy:
            w = min(rng.choice(weights)-1, len(others))
            g[i] = j + sum(rng.sample(others, w))
        else:
            g[i] = j
    return g


def search(p, n, groups, profile, seed):
    order = index(p, n)
    rng = Random(seed)
    pivots = [0]*len(order)
    matrices = [None]*len(groups)
    total = 0
    for i, block in sorted(enumerate(groups), key=lambda z: -len(z[1])):
        for attempt in range(160):
            weights = next(w for j, w in profile if attempt < j)
            g = matrix(block, n, rng, weights)
            cols = [column(a, 0, g, order) for a in block]
            new = []
            for x in cols:
                while x and pivots[x.bit_length()-1]:
                    x ^= pivots[x.bit_length()-1]
                if not x:
                    break
                k = x.bit_length()-1
                pivots[k] = x
                new.append(k)
            if len(new) == len(block):
                break
            for k in new:
                pivots[k] = 0
        else:
            return None
        total += sum(x.bit_count() for x in cols)
        matrices[i] = sum(k.bit_length() << (24*(j.bit_length()-1)+8*r)
                          for j, a in g.items() for r, k in enumerate(bits(a)))
    return matrices, total


def solve(p, n, groups):
    profiles = [
        [(1, [1]), (6, [1, 2]), (12, [1, 2, 2]),
         (24, [2, 2, 2, 3]), (160, [2, 3])],
        [(8, [1, 2]), (16, [1, 2, 2]), (160, [2, 2, 3])],
        [(160, [2, 2, 2, 3])], [(160, [2, 3])], [(160, [3])],
    ]
    for j, profile in enumerate(profiles):
        result = search(p, n, groups, profile, 0)
        if result is not None:
            matrices, nz = result
            return j, matrices, nz
    raise ValueError('no full-rank proposal')


def array(xs):
    return '[' + ','.join(hex(x) for x in xs) + ']'


HEADER = '''module
import TR31.BinaryProposal
public import TR31.BinaryLeaf

/- Generated with code/binary_orbit.py. -/
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 200000000
set_option Elab.async false
namespace TR31.Binary

'''


def theorem(q, p, n, groups, matrices):
    words = array(sum(x << (n*i) for i, x in enumerate(b)) for b in groups)
    return f'''namespace Leaf{q:04d}
@[expose] public def groups : List (List ℕ) := binaryGroups% {n} {words}
private def g : ℕ → ℕ := binaryMaps% {array(matrices)}
private def u : ℕ → ℕ := binaryInverse% {p} {n} {words} {array(matrices)}
public theorem valid : Independent {p} {n} groups :=
  sound _ _ groups u g (by decide +kernel)
#print axioms valid
end Leaf{q:04d}

'''


def generate(keys, destination, batch, start, stop):
    destination.mkdir(parents=True, exist_ok=True)
    for first in range(start, stop, batch):
        body = HEADER
        for q in range(first, min(first+batch, stop)):
            p, n, groups = keys[q]
            profile, matrices, nz = solve(p, n, groups)
            body += theorem(q, p, n, groups, matrices)
            print(q, p, n, len(groups), sum(map(len, groups)), profile, nz, flush=True)
        (destination / f'Leaves{first:04d}.lean').write_text(body+'end TR31.Binary\n')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--directory', type=Path, default=Path('certificates/orbits'))
    parser.add_argument('--output', type=Path, default=Path('lean/TR31/Binary'))
    parser.add_argument('--batch', type=int, default=10)
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--stop', type=int)
    args = parser.parse_args()
    keys = routes(args.directory, False)
    generate(keys, args.output, args.batch, args.start, args.stop or len(keys))


if __name__ == '__main__':
    main()

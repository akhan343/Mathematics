"""Two homogeneous exclusions for the marked SP-03 datum over F_1009.

Both tests impose tr(YD)=0. With B=YD and C=JYJD, the additional
quadratic and quartic are tr(C B), tr(C B^3) or tr(B^2), tr(B^4).
All columns are ordinary monomials. No divisions by chart coordinates.
"""
from itertools import combinations_with_replacement
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import os
import platform
import resource
import subprocess
import sys
import time

import flint
import numpy as np
from sym_place_rank import (DATA, array, grades, matrix, p, profile, prolong,
                            require, slice_basis)

SIZES = {
    'polar': [400, 2641, 8097, 8415, 6854, 4844, 2301, 509, 38, 1, 0],
    'nil':   [400, 2641, 8097, 8354, 6825, 4816, 2301, 509, 38, 1, 0],
}


def prepare(test, path, alternate):
    pairs = list(combinations_with_replacement(range(32), 2))[::-1]
    datum, basis, tag = slice_basis(DATA['marked'], simple=alternate)
    d = array(datum)
    b = np.array([array(x) for x in basis])
    require(np.array_equal(d, d.T), 'symmetric datum')
    eye = np.eye(4, dtype=np.int64)
    jmat = np.block([[0*eye, eye], [-eye, 0*eye]])
    # Impose the trace hyperplane by eliminating a nonzero pivot. The
    # vacated variable is kept as a zero variable to preserve table widths.
    tr = (b@d).trace(axis1=1, axis2=2) % p
    v = int(np.flatnonzero(tr)[0 if alternate else -1])
    require(all(tag[i] == 0 for i in np.flatnonzero(tr)), 'trace character')
    b = (b-tr[:, None, None]*pow(int(tr[v]), -1, p)*b[v]) % p
    require(not np.any(b[v]) and matrix(b.reshape(32, 64)).rank() == 31, 'trace chart')
    require(not np.any((b@d).trace(axis1=1, axis2=2) % p), 'trace zero')
    B = b@d % p
    C = (jmat@b@jmat@d) % p if test == 'polar' else B

    def side(x):
        a = x.T@x@jmat
        return (x.T@jmat@x-a-a.T) % p

    def equations(x):
        return np.stack([side(x), side(x.T)]).ravel()

    sq = [equations(x) for x in b]
    quad = np.array([sq[i] if i == j else equations(b[i]+b[j])-sq[i]-sq[j]
                     for i,j in pairs]).T % p
    zeros = np.eye(len(pairs), dtype=np.int64)[[i for i,w in enumerate(pairs) if v in w]]
    trace2 = np.array([np.trace(C[i]@B[j] if i == j else C[i]@B[j]+C[j]@B[i])
                       for i,j in pairs]) % p
    r = np.concatenate([quad, zeros, trace2[None, :]])
    free, _ = profile(r)
    reduced, k = matrix(r).rref()
    quad = array(reduced)[:k]
    deg = grades(pairs, tag)
    for row in quad:
        require(len(set(deg[row != 0])) == 1, 'quadratic grading')
    words2 = [pairs[i] for i in free]
    # Cubic normal forms and coefficients of (B^3)^t. For each last
    # factor use each distinct variable once, even if its exponent exceeds one.
    cols3 = list(combinations_with_replacement(range(32), 3))[::-1]
    col3 = grades(cols3, tag)
    square = {(i,j): (B[i]@B[j] if i == j else B[i]@B[j]+B[j]@B[i]) % p
              for i,j in pairs}
    cube = []
    for w in cols3:
        a = np.zeros((8, 8), dtype=np.int64)
        for i in set(w):
            t = list(w)
            t.remove(i)
            a += B[i]@square[tuple(t)]
        cube.append(a.T.ravel() % p)
    cube = np.array(cube)
    words3, normal, blocks = [], {}, []
    for c in sorted(set(tag)):
        mask = np.flatnonzero(col3 == c)
        cols = [cols3[i] for i in mask]
        rows = prolong(quad, pairs, cols, tag, c)
        free, out = profile(rows)
        words3 += [cols[i] for i in free]
        normal.update(zip(cols, out))
        blocks.append(cube[mask].T@out % p)
    cube = np.concatenate(blocks, axis=1)
    require(all(w[1:] in words2 for w in words3), 'suffix property')
    require([len(words2), len(words3)] == SIZES[test][:2], 'initial sizes')
    with open(path, 'wb') as stream:
        def write(a, dtype=np.int32):
            np.asarray(a, dtype=dtype).tofile(stream)
        write([*tag, 0, len(words2), len(words3)])
        ids = {w:k for k,w in enumerate(words2)}
        write([[tag[i]^tag[j], i, j] for i,j in words2])
        write([[tag[i]^tag[j]^tag[k], i, ids[j,k]] for i,j,k in words3])
        for i in range(33):
            for j,k in words2:
                a = normal[tuple(sorted((i%32,j,k)))]
                write(a if i < 32 else np.zeros_like(a), np.uint16)
        quartic = C.reshape(32,64)@cube % p
        for i, row in enumerate(quartic):
            require(not np.any(row[grades(words3,tag) != tag[i]]), 'quartic character')
        write(quartic, np.uint16)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--alternate', action='store_true',
                        help='use the sum-and-difference basis and first trace pivot')
    parser.add_argument('--save-tail', type=Path, help='save the suffix links and degree-ten tables')
    parser.add_argument('--save-four', type=Path, help='save just the invariant quartic blocks')
    args = parser.parse_args()
    if args.save_four:
        require(args.alternate and not args.save_tail, '--save-four requires the alternate chart only')
        args.save_four.mkdir(parents=True, exist_ok=True)
    alternate = args.alternate
    if args.save_tail:
        require(alternate, 'the formal proof uses the alternate chart')
        args.save_tail.mkdir(parents=True, exist_ok=True)
    print('alternate chart', alternate)
    start = time.monotonic()
    print(sys.version.split()[0], platform.system(), platform.machine(),
          'NumPy', np.__version__, 'python-flint', flint.__version__, flush=True)
    require(p == 1009 and DATA['marked'] == (1,5,12,70,23,68,83,37,7,11), 'datum')
    print('prime', p, 'marked datum', *DATA['marked'], flush=True)
    with TemporaryDirectory() as tmp:
        exe, data = Path(tmp)/'trace', Path(tmp)/'data'
        src = Path(__file__).with_suffix('.cpp')
        cc = os.getenv('CXX', 'c++')
        print(subprocess.check_output([cc, '--version'], text=True).splitlines()[0], flush=True)
        libs = ['-framework', 'Accelerate'] if sys.platform == 'darwin' else ['-lblas']
        subprocess.run([cc, '-O3', '-std=c++17', str(src), *libs, '-o', str(exe)], check=True)
        for test, expected in SIZES.items():
            prepare(test, data, alternate)
            env = os.environ.copy()
            env.pop('SP03_TRACE_FOUR', None)
            if args.save_four:
                env['SP03_TRACE_FOUR'] = str(args.save_four/(test+'.4'))
            if args.save_tail:
                env['SP03_TRACE_SAVE'] = str(args.save_tail/test)
            result = subprocess.run([str(exe), str(data)], env=env, capture_output=True, text=True)
            if result.returncode:
                print(result.stdout, result.stderr)
                result.check_returncode()
            if args.save_four:
                print(test, 'invariant quartics', env['SP03_TRACE_FOUR'], flush=True)
                continue
            sizes = [int(line.split()[-1]) for line in result.stdout.splitlines()
                     if line.startswith('degree ')]
            print(test, 'degree 2 through 12', *sizes, flush=True)
            require(sizes == expected and sizes[-1] == 0, 'projective elimination')
    print('elapsed seconds', round(time.monotonic()-start,3), 'maxrss children',
          resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)


if __name__ == '__main__':
    main()

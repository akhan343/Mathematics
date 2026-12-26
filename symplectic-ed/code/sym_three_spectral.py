"""Tests on the last homogeneous multiplication table for sym_three.py."""
import numpy as np

from sym_place_rank import DATA, array, matrix, p, require, slice_basis


def exact_product(a, b):
    # Both arguments have entries in [0,1008]. All products and partial
    # sums fit the exact integer range of binary64, independently of order.
    require(a.shape[-1] * (p - 1)**2 < 2**53, 'dot lengths')
    return np.rint(np.asarray(a, dtype=float) @ np.asarray(b, dtype=float)).astype(np.int64) % p


def read_table(filename):
    """Read the degree e-1 and e word lists and the compressed product rows."""
    with open(filename, 'rb') as f:
        color = np.fromfile(f, dtype=np.int32, count=33)

        def read_basis():
            n, = np.fromfile(f, dtype=np.int32, count=1)
            return np.fromfile(f, dtype=np.int32, count=4*n).reshape(n, 4)

        prev, curr = read_basis(), read_basis()
        data = np.fromfile(f, dtype=np.uint16)
    require(data.max() < p, 'residues')
    sectors = sorted(set(color))
    rows = {c: np.flatnonzero(prev[:, 0] == c) for c in sectors}
    cols = {c: np.flatnonzero(curr[:, 0] == c) for c in sectors}
    t = {}
    pos = 0
    for i, w in enumerate(color):
        sizes = np.array([len(cols[c ^ w]) for c in prev[:, 0]], dtype=np.int64)
        ix = pos + sizes.cumsum() - sizes
        for c, indices in rows.items():
            r = len(cols[c ^ w])
            t[c, i] = data[ix[indices, None] + np.arange(r)]
        pos += sizes.sum()
    require(pos == len(data), 'table format')
    for h, ix in rows.items():
        require(len(ix) == len(cols[h]) and np.array_equal(t[h, 0], np.eye(len(ix))),
                'x0 action')
    return t, color


def check_gram(t, color, basis):
    """Expand e0 B_i B_j, where e0 reads the power of x0.
    This row vanishes in each of the four output sectors for each Gram entry.
    """
    coeff = np.array([x @ y.T for x in basis for y in basis]).reshape(32, 32, 64) % p
    out = {g: np.zeros((64, t[g, 0].shape[0]), np.int64) for g in set(color)}
    for h in sorted(set(color)):
        ids = np.flatnonzero(color[:32] == h)
        rows = np.array([t[0, i][-1] for i in ids], np.int64)
        for j in range(32):
            out[h ^ color[j]] += coeff[ids, j].T @ exact_product(rows, t[h, j])
    require(all(not np.any(v % p) for v in out.values()), 'opposite Gram')
    print('opposite Gram 64 entries vanish in all sectors', flush=True)


def verify(filename, one):
    t, color = read_table(filename)
    d, basis, _ = slice_basis(DATA['marked'])
    d = array(d)
    basis = np.array([array(q) for q in basis])
    if not one:
        check_gram(t, color, basis)
    zero = np.zeros((4, 4), int)
    eye = np.eye(4, dtype=int)
    j = np.block([[zero, eye], [-eye, zero]])
    tests = [('trace', basis)]
    if not one:
        tests.append(('signed', j @ basis @ j))
    for kind, v in tests:
        # The symmetric coefficient matrix represents the quadratic as
        # a double sum over ordered indices. Here 505 is the inverse of two.
        coeff = np.einsum('iab,jba->ij', v @ d, basis @ d)
        coeff = ((coeff + coeff.T) * 505) % p
        require(not np.any(coeff[np.not_equal.outer(color[:32], color[:32])]),
                'invariant weight')
        out = np.zeros_like(t[0, 0], dtype=np.int64)
        for i in range(32):
            if not np.any(coeff[i]):
                continue
            h = color[i]
            r = sum(int(coeff[i, j]) * t[h, j].astype(np.int64)
                    for j in range(32) if coeff[i, j]) % p
            out += exact_product(t[0, i], r)
        f = matrix(out % p)
        rank = f.rank()
        require(rank == f.nrows() == (232 if one else 1516), kind)
        print(kind, 'rank', rank, 'of', f.nrows(), flush=True)

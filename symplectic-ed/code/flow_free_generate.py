"""Regenerate all 314 free-orbit center and inverse-Jacobian proposals.

The input is the ordered archive certificates/diagonal-free.npz. Four Newton
steps with FLINT acb numbers only propose centers. The check reads the decimal
packing back and evaluates PrimeLift.eqs and all 64 columns of PrimeLift.slope
independently over Gaussian integers. It tests componentwise residual bounds.
The implication from those bounds to exact simple roots belongs to Lean.

Run without options for an in-memory regeneration and check. --output-dir DIR
also emits 0.txt through 313.txt. --verify-dir DIR only reads and checks
packed certificates and never calls the numerical solver.
"""

import argparse
import hashlib
import platform
import resource
import sys
import time
from pathlib import Path

import flint as fl
import numpy as np

SOURCE = Path(__file__).resolve().parents[1] / "certificates" / "diagonal-free.npz"
PRECISION = 240
COUNT = 314
# -Matrix.J (Fin 4) in Lean has the identity in the top right block.
J = np.roll(np.diag(np.array([1] * 4 + [-1] * 4, dtype=object)), 4, axis=1)
IDENTITY = fl.fmpz_mat(64, 64, [int(i == j) for i in range(64) for j in range(64)])


def residual(d, x):
    a = (d - x).T @ x @ J
    return x.T @ J @ x - J + a + a.T


def jacobian(d, x):
    """Dense, unsplit derivative in row-major order."""
    a, u, v = d - x, J @ x, x @ J
    z = np.zeros((8, 8, 8, 8), dtype=object)
    for k in range(8):
        for col in range(8):
            r = z[:, :, k, col]
            r[col, :] += u[k, :] - v[k, :]
            r[:, col] -= u[k, :] + v[k, :]
            j = (col + 4) % 8
            w = a[k, :] if col < 4 else -a[k, :]
            r[:, j] += w
            r[j, :] += w
    return z.reshape((64, 64))


def acb_matrix(a):
    return fl.acb_mat(*a.shape, list(a.flat))


def exact_acb(a):
    parts = [fl.acb(float(t.real), float(t.imag)) for t in a.flat]
    return np.array(parts, dtype=object).reshape(a.shape)


def dyad(a, scale):
    def digit(t):
        z = (t * scale + 0.5).floor().unique_fmpz()
        if z is None:
            raise ArithmeticError("ambiguous rounding")
        return int(z)

    return [[digit(z.real), digit(z.imag)] for z in a]


def polish(d, x):
    """Propose a point and an approximate right inverse, with no random inputs."""
    d, x = exact_acb(d), exact_acb(x)
    for _ in range(4):
        m = acb_matrix(jacobian(d, x))
        f = fl.acb_mat(64, 1, list(residual(d, x).flat))
        y = m.solve(f, algorithm="approx")
        updated = [(a - b).mid() for a, b in zip(x.flat, y.entries())]
        x = np.array(updated, dtype=object).reshape(8, 8)
    inv = acb_matrix(jacobian(d, x)).inv()
    return dyad(x.flat, 1 << 144), dyad(inv.entries(), 1 << 32)


def packed(nums, width):
    x = 0
    off = 1 << (width - 1)
    for t in reversed(nums):
        if not -off <= t < off:
            raise ArithmeticError(("digit out of range", t, width))
        x = (x << width) + t + off
    return str(x)


def emit(x, y):
    """Write one center and 128 words. Lane 8k+l contains the entry of Y_kl."""
    lines = [packed([t for pair in x for t in pair], 155)]
    lines.extend(
        packed([y[64 * i + j][k] for j in range(64)], 56)
        for i in range(64) for k in range(2)
    )
    return "\n".join(lines) + "\n"


def unpack(x, width, count):
    if not 0 <= x < 1 << (width * count):
        raise ArithmeticError("noncanonical packing")
    mask = (1 << width) - 1
    bias = 1 << (width - 1)
    return [((x >> (width * i)) & mask) - bias for i in range(count)]


def readback(out):
    """Read the exact numbers to be fed to Lean, including their packing."""
    nums = list(map(int, out.splitlines()))
    if len(nums) != 129:
        raise ArithmeticError("expected center followed by 128 packed vectors")
    x = unpack(nums[0], 155, 128)
    y = [unpack(v, 56, 64) for v in nums[1:]]
    return (
        [fl.fmpz_mat(8, 8, x[j::2]) for j in (0, 1)],
        [fl.fmpz_mat(y[j::2]) for j in (0, 1)],
    )


def matrix_unit(n, i):
    a = fl.fmpz_mat(n, n)
    a[i // n, i % n] = 1
    return a


BASIS = [matrix_unit(8, i) for i in range(64)]
FORM = fl.fmpz_mat(8, 8, list(J.flat))


def full_slope(d, x):
    """Construct each column from the displayed slope formula on a basis matrix."""
    cols = []
    for h in BASIS:
        b = (d - x).transpose() * h * FORM - h.transpose() * x * FORM
        a = h.transpose() * FORM * x + x.transpose() * FORM * h + b + b.transpose()
        cols.append(a.entries())
    return fl.fmpz_mat(cols).transpose()


def norm(*matrices):
    return int(max(abs(t) for a in matrices for t in a.entries()))


def verify(d, out):
    """Exact Gaussian arithmetic in the orientation of PrimeLift.eqs and slope."""
    (x, y), (u, v) = readback(out)
    r, s = d
    j = FORM
    ar = ((r-x).transpose()*x - (s-y).transpose()*y) * j
    ai = ((s-y).transpose()*x + (r-x).transpose()*y) * j
    er = x.transpose()*j*x - y.transpose()*j*y - (1 << 288)*j + ar + ar.transpose()
    ei = x.transpose()*j*y + y.transpose()*j*x + ai + ai.transpose()
    e = norm(er, ei)
    if e > 1 << (288 - 111):
        raise ArithmeticError(("equation residual", e))
    m, n = full_slope(r, x), full_slope(s, y)
    sr = m*u - n*v - (1 << 176)*IDENTITY
    si = m*v + n*u
    a = norm(sr, si)
    if a > 1 << (176 - 11):
        raise ArithmeticError(("slope error", a))
    return e, a


def main():
    p = argparse.ArgumentParser(description=__doc__)
    options = p.add_mutually_exclusive_group()
    options.add_argument("--output-dir", type=Path)
    options.add_argument("--verify-dir", type=Path)
    args = p.parse_args()
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(10000)
    if args.output_dir:
        args.output_dir.mkdir(parents=True, exist_ok=True)
    with np.load(SOURCE, allow_pickle=False) as data:
        d = np.diag(data["diagonal"])
        centers = data["centers"]
        expected = np.array([5+1j, 6+6j, 2-6j, 1-10j, -8-1j, 10-4j, 4+5j, -8+10j]) / 4
        if not np.array_equal(data["diagonal"], expected):
            raise ArithmeticError("unexpected diagonal")
    if centers.shape != (COUNT, 8, 8) or not np.isfinite(centers).all():
        raise ArithmeticError("unexpected center archive")
    print("Python", platform.python_version(), "NumPy", np.__version__, "python-flint", fl.__version__)
    print("input sha256", hashlib.sha256(SOURCE.read_bytes()).hexdigest())
    print("integer verification only" if args.verify_dir else f"{PRECISION}-bit Newton, no RNG")
    di = [fl.fmpz_mat(8, 8, [int(t*4) << 142 for t in a.flat]) for a in (d.real, d.imag)]
    fl.ctx.prec = PRECISION
    err, slope = 0, 0
    digest = hashlib.sha256()
    t = time.monotonic()
    for i, center in enumerate(centers):
        name = f"{i}.txt"
        if args.verify_dir:
            out = (args.verify_dir / name).read_bytes().decode("ascii")
        else:
            out = emit(*polish(d, center))
        e, a = verify(di, out)
        err, slope = max(err, e), max(slope, a)
        encoded = out.encode("ascii")
        digest.update(encoded)
        if args.output_dir:
            (args.output_dir / name).write_bytes(encoded)
    print("ordered certificate sha256", digest.hexdigest())
    print("checked", COUNT, "centers and", COUNT * 64, "inverse columns")
    print("max equation", err, "/ 2^288, max slope", slope, "/ 2^176")
    print("seconds", time.monotonic() - t, "maxrss (Darwin bytes, Linux KiB)",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__ == "__main__":
    main()

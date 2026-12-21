"""Diagonal rank-three Newton pilot. No certification or completeness test."""
import numpy as np, time, resource, sys
start = time.monotonic()
rng = np.random.default_rng(670934)
d = np.array([1.1, 2.32, 3.7, -3.1, -1.37, 1.65])
J = np.kron([[0, 1], [-1, 0]], np.eye(3))

def trans(a):
    return a.swapaxes(-1, -2)
U = np.diag(d)

def fx(x):
    r = trans(U - x) @ x @ J
    return trans(x) @ J @ x - J + r + trans(r)
H = np.eye(36).reshape(1, 36, 6, 6)

def jac(x):
    y = x[:, None]
    r = trans(U - y) @ H @ J - trans(H) @ y @ J
    m = trans(H) @ J @ y
    return (m - trans(m) + r + trans(r)).reshape(-1, 36, 36)

def solve(x):
    for i in range(35):
        with np.errstate(all='ignore'):
            v = fx(x)
            err = np.abs(v).max(axis=(1, 2))
            ix = (err > 1e-12) & (err < 1000000000.0)
            y = x[ix]
            if not len(y):
                break
            try:
                x[ix] -= np.linalg.solve(trans(jac(y)), v[ix].reshape(-1, 36, 1)).reshape(-1, 6, 6)
            except np.linalg.LinAlgError:
                x[ix] += 1e-07
    return x[np.abs(fx(x)).max(axis=(1, 2)) < 1e-10]
found = {}

def label(x):
    e = np.abs(x) > 1e-06
    b = e[:3, :3].sum() + e[:3, 3:].sum()
    return (b, np.max(np.abs(x[0]) - np.abs(x[:, 0])) > 1e-06)

def tally(xs):
    for x in xs:
        k = tuple((x * 100000.0).round().ravel())
        if k not in found:
            found[k] = x

def summary():
    from collections import Counter
    print(len(found), Counter(map(label, found.values())), time.monotonic() - start)
    for lab in sorted(set(map(label, found.values()))):
        a = [x for x in found.values() if label(x) == lab]
        print(lab, 'diags', len(set((tuple(x.diagonal().round(5)) for x in a))))
        if lab[0] >= 10:
            print(a[0].round(3))
for b in range(150):
    x = (rng.standard_normal((128, 6, 6)) + 1j * rng.standard_normal((128, 6, 6))) * [0.35, 0.65, 1, 1.6][b % 4]
    tally(solve(x))
    if b in (9, 49, 149):
        summary()
print(np.__version__, sys.version, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)

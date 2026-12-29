#!/usr/bin/env python3
"""Generate the quartic proof records in dimensions 145 through 234.

The number and order of the quartic cuts vary. Each cubic residual may use
one additional cut. The Lean checker reconstructs that cut deterministically.
Only Python 3 and the companion opening4.py are required for generation.
"""
from math import comb
from pathlib import Path

from opening4 import conclusion, section, terminal

TARGET = Path('lean/TR31/Bridge4')
LOW, HIGH, SPAN = 145, 234, 10


def openings(N, s):
    d, M = 4*N-15, comb(N, 4)
    lo, hi = sorted((0, M-s*d))
    offsets = range(0, max(-4, lo-1), -1) if lo < 0 else range(0, min(4, hi+1))
    for delta in offsets:
        t, base = divmod(s*(d-4)-comb(N-1, 4)+delta, d-N)
        for j in range(4):
            h, residue = divmod(base+(d-N)*j, 4)
            if residue == 0 and h:
                yield h, t-j, delta


def cubic(b, u, w, e, z, t):
    if min(w, e, z) < 0:
        return False
    if z >= 9*b and z+4*e >= 21*b and (u+w+t)*(3*b+1) <= comb(b+3, 3):
        return True
    room = comb(b+2, 2)-3*u-w-2*t
    y = 6+room%3
    l, d = (room-y)//3, b-1
    return (l >= 9*d and l+4*(e-l-2*y) >= 21*d and
            (u+w+t)*(3*d+1) <= comb(d+3, 3) and e >= l+2*y)


def next_cut(b, A, B, h, drop, goal, slim):
    """Prefer collecting free lines early, reserving stars for later steps."""
    R, D = comb(b+3, 3)-4*A-B-8*h+drop, 3*(b-1)
    cap = min(B-drop, 2*R//(2*b-1))
    if cap < 0:
        return None
    start = max(0, (R-b*cap+D-1)//D)
    best = None
    for i in range(start, min(A, R//D)+1):
        rem = R-D*i
        j = min(cap, 2*rem//(2*b-1))
        t = b*j-rem
        if best and j//2 < best[0][0]:
            break
        if not (0 < 2*t <= j and cubic(b, i, j-2*t, A-i, B-j-drop, t)):
            continue
        slack = B-j+i-goal*b
        key = (t, -j) if b > slim or slack >= 0 else (slack, t)
        if not best or key > best[0]:
            best = key, (i, j, t)
    return best[1] if best else None


def certificate(N, s):
    for h, B, delta in sorted(openings(N, s))[:4]:
        A, b = s-B-2*h, N-5
        room = comb(N-2, 2)-3*B
        y = 6+room%3
        l = (room-y)//3
        z = l-max(0, delta-comb(N, 4)+s*(4*N-15))
        e = A-l-2*y
        if e < 0 or z < 9*b or z+4*e < 33*b or B*(3*b+1) > comb(N-2, 3):
            continue
        first_drop = max(0, -delta)
        for goal, slim in [(26, 90), (30, 100), (20, 82)]:
            a, c, b = A, B, N-5
            cuts = []
            while b >= 15 and not terminal(b, a, c, h):
                cut = next_cut(b, a, c, h, 0 if cuts else first_drop, goal, slim)
                if not cut:
                    break
                i, j, t = cut
                cuts.append(cut)
                a, c, b = a-i, c+i-j, b-1
            if cuts and terminal(b, a, c, h):
                assert all(0 <= i < 65536 and 0 <= j < 65536 and t >= 0 for i,j,t in cuts)
                packed = [i+(j<<16)+(t<<32) for i,j,t in cuts]
                return [N-1, s, A, B, h, l, y, z, first_drop, packed[0]], packed[1:]
    raise ArithmeticError((N, s))


if __name__ == '__main__':
    TARGET.mkdir(exist_ok=True)
    for start in range(LOW, HIGH+1, SPAN):
        text = section(start, start+SPAN, low=LOW, span=SPAN, name='Bridge4', find=certificate)
        (TARGET / f'Rows{start}.lean').write_text(text)
    TARGET.with_suffix('.lean').write_text(conclusion(low=LOW, high=HIGH, span=SPAN, name='Bridge4'))

"""Certificates for the 39-test theorem. Run with --lean to emit Table.lean's generated suffix."""
from collections import Counter
from itertools import product
import sys

ORDER = "0123456"
# Masks use bit i for the pair of offsets at distance i from center.
# Orders map new coordinates to old ones.
ORDERS = {
    8: (ORDER, "0234561"),
    12: ("0126354", "0453126"),
    16: (ORDER, "2456301"),
    20: (ORDER, "0345612"),
    24: (ORDER, "2345601"),
    25: (ORDER, "3456012"),
    26: (ORDER, "3456012"),
    28: (ORDER, "0345612"),
    29: (ORDER, "0345612"),
    30: ("0123465", "4015326"),
}
# Convert from diagonal offsets in the search to antidiagonals in Lean.
ORDERS = {s: (r, ''.join(str(6-int(c)) for c in t[::-1])) for s, (r,t) in ORDERS.items()}
Q = [1, 2, 2, 3, 4, 5, 5, 5, 4, 3, 2, 2, 1]


def check():
    if sum(Q) != 39:
        raise ValueError(Q)
    for bits in range(128):
        rows, cols = ORDERS.get(bits % 32, (ORDER, ORDER))
        if sorted(rows) != list(ORDER) or sorted(cols) != list(ORDER):
            raise ValueError(bits)
        T = {z for z in range(13) if (bits >> abs(z-6)) & 1}
        widths = Counter(rows.index(str(i)) + cols.index(str(j))
                         for i, j in product(range(7), repeat=2) if i+j in T)
        count = sum(min(w, 4) for w in widths.values())
        if count > sum(Q[z] for z in T) + int(not T <= {6}):
            raise ValueError((bits, count, T))


def lean():
    orders = [ORDER] + sorted({v for u in ORDERS.values() for v in u} - {ORDER})
    for i, order in enumerate(orders[1:], 1):
        f = '!' + repr([order.index(t) for t in ORDER])
        g = '!' + repr([int(t) for t in order])
        print(f"""def cert{i} : Perm where
  toFun := {f}
  invFun := {g}
  left_inv := by decide +kernel
  right_inv := by decide +kernel
""")
    print("""set_option maxHeartbeats 0 in
private theorem masks (a b c d e f g : Bool) :
    ∃ U V, ok U V (mask a b c d e f g) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e""")
    for vals in product([0, 1], repeat=5):
        key = sum(v << i for i, v in enumerate(vals))
        i, j = [orders.index(o) for o in ORDERS.get(key, (ORDER, ORDER))]
        print(f"  · refine ⟨cert{i},cert{j},?_⟩\n    cases f <;> cases g <;> decide +kernel")


if __name__ == "__main__":
    check()
    if '--lean' in sys.argv:
        lean()
    else:
        print("Verified projection costs for all 128 symmetric supports and 39 total readings.")

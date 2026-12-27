"""Independent grid interpolation and coefficient audit for the sharp volume test.

Read only the three subdivision strings from the proof generator. Form the
two scalar inequalities at each grid point from the moment and remainder
formulas, then interpolate and subdivide in the normalized Bernstein basis.
"""
import ast
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from interval_check import INDEX, DEG, Q, coefficients
from spin_audit import audit


def extract():
    tree = ast.parse(Path(__file__).with_name("spin_sharp.py").read_text())
    for node in tree.body:
        if isinstance(node, ast.Assign) and node.targets[0].id == "trees":
            return ast.literal_eval(node.value)
    raise ValueError("Missing subdivision data")


def values(grid_x, p, l, n):
    s = Q(61, 67)
    L = 3*l
    m = L*p
    N = L**2 + (6-L)*(L-m)*n

    def pair(low, t, k, w, tau, eta):
        x = Q(99, 100)*grid_x if low else grid_x
        u = m*(1-x)
        c = (9 + 3*s*x - 2*s*u)/8
        M = Q(2) if low else Q(13, 4)-7*u/6
        if t is None:
            t = M
        k, w, tau, eta = map(Q, (k, w, tau, eta))
        center = Q(6, 5)
        r = s*u
        b = (18-6*s*(3*x+u)+9*(s*(x-u/6))**2-4*c**2
             -s**3*((x-u/6)**3-u*(108*x*x-36*x*u-5*u*u)/216))
        tilt = 2*s**3*u*(x-u/2)/3
        # Shift the operator and then retain the movable vector test.
        h = (b-3*s*r/4*(x+2*u/3)+3*r*L*(1+s*x/4)-2*r*N
             +2*m/3*(c**2-r*c+3*s*r/8*(x+2*u/3)+(r-2*c)*L+N)
             +4*r/3*(N-m*L-c*(L-m))
             +2*eta/3*(2*(6*center+t-6*c-r*L-m*(L-c-r/2))-eta*(6-m)))
        Y = s*(2*m-r)-2*w*tau*s*r
        Z = -s*(3*r+m*(r+2*c+2*eta))-(1+w)*tilt
        if w:
            off = 2-4*k/7
            Z -= w*s*r*(2*m*(1-tau)+7*t*off/3)
            D = r*(-2*k*(L-center)+18*k*k*r/35+315*s*(x+off**2*u/6)/4)
            slope = 2*(3*center-2*c-k*r/5)/3
            A = (b+4*(c-center)**2+r*(3*L-2*N+2*k/3*(N-2*center*L+center**2)
                 +s*x*(L-(1-tau)**2*(L-m))))
            v = Q(3, 4)
            h += w*(A+t*(slope-(30*v**2+M+D)/(90*v)))
        return h, h**2-x*u/6*((Y*L+Z)**2+Y**2*(N-L**2))

    yield pair(False, 0, 0, 0, 0, 0)
    yield pair(False, None, 0, 0, 0, "11/50")
    yield pair(True, 0, 0, 0, 0, 0)
    for params in [("9/2", 1, 1, 0), ("9/2", 3, 0, 0),
                   ("19/4", 8, 0, 0), ("19/4", 60, 0, 0)]:
        yield pair(True, 0, *params) + pair(True, 2, *params)
    for params in [(3, "2/5", 0, 0), (4, "1/2", 2, "1/50"),
                   (4, 1, 2, "1/25"), (4, 1, 3, "1/25"), ("19/4", 1, 2, "1/25")]:
        yield pair(False, 2, *params) + pair(False, None, *params)


def run():
    samples = {ix: list(values(*(Q(j, d) for j, d in zip(ix, DEG)))) for ix in INDEX}
    data = [[coefficients({ix: samples[ix][j][k] for ix in INDEX})
             for k in range(len(row))] for j, row in enumerate(samples[INDEX[0]])]
    high, low, middle = extract()
    audit(high, data, "ab")
    audit(low, data, "cdefg")
    audit(middle, data, "ahijkl")
    f = lambda s: Q(324, 25) - Q(108, 5)*s + 9*s*s - s**3
    a, b = Q(910432, 1000000), Q(910433, 1000000)
    if not f(a) > 0 > f(b):
        raise ArithmeticError("Bad endpoints")
    print("Endpoint values", f(a), f(b))


if __name__ == "__main__":
    run()

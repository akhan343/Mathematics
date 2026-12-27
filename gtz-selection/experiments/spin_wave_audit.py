"""Reconstruct all six variance certificates by rational interpolation.

Only the subdivisions and the chosen rational parameters are read from
spin_wave.py. The proof's shifted operator square is evaluated before
collecting the coefficients of the two mixed terms. The sign test then
uses independent normalized Bernstein interpolation and subdivision.
"""
import ast
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from interval_check import INDEX, DEG, Q, coefficients
from spin_audit import audit


def extract():
    tree = ast.parse(Path(__file__).with_name("spin_wave.py").read_text())
    rows = {}
    for node in tree.body:
        if not isinstance(node, ast.Assign):
            continue
        key = node.targets[0].id
        if key in ("paths", "par") and key not in rows:
            rows[key] = ast.literal_eval(node.value)
    return rows["paths"], rows["par"]


def values(case, params, grid_x, p, l, n):
    s = Q(183, 200)
    w, eta, g, b, eps = [Q(str(z)) for z in params]
    x = [grid_x, grid_x, grid_x*49/50, 1-grid_x/50, grid_x, grid_x][case]
    start = [Q("7/2"), Q("5/2"), Q(0), Q("3/25")-6*(1-x), Q("2/5"), Q("3/2")][case]
    end = [Q("7/2"), Q("7/2"), Q("2/5"), Q("2/5"), Q("3/2"), Q("5/2")][case]
    L = 3*l
    m = L*p
    N = L**2 + (6-L)*(L-m)*n
    u = m*(1-x)
    r = s*u
    c = (9+3*s*x-2*r)/8
    z = c+eta
    f = 1+w*(1-g)
    t = 3*s/2
    k = Q(7, 2)
    a = Q(6, 5)

    def test(V, rho, omega):
        det_upper = ((x-u/6)**3 - u*(108*x*x-36*x*u-5*u*u)/216
                     + 2*u*(x-u/2)*rho/3)
        base = 18-6*s*(3*x+u)+9*s*s*(x-u/6)**2-s**3*det_upper-4*c*c
        old = base+3*r*L-2*r*N+s*r*(3*x*L/4-3*omega-3*(x+4*rho+2*u/3)/4)
        # Correct the scalar and Jordan shifts, then remove the rank-one
        # term and retain the lower bound on the shifted operator square.
        scalar = 2*eta*(6*a+V)+6*(c*c-z*z)
        jordan = t*t*u*((1-f*f)*x/2+2*(1-f)*rho
                        + ((1-f*f)*x*L+4*(1-f)*omega)/6)
        remove = 2*r*(N+t*(f*omega+u*L/3)-z*L)-r*r*L
        d = z+r/2
        retain = m*(N+t*t*f*f*x*u/6+d*d+2*t*f*omega-2*d*L-2*t*f*d*rho)
        lower1 = old+2*(scalar+jordan+remove+retain)/3
        # Independent Cauchy estimate in the other Jordan direction.
        moved = m*(x-2*rho)+(2*b-b*b)*x*(L-m)+2*b*(m*rho-omega)
        norm = end-2*k*r*(L-a)+18*(k*r)**2/35+315*s*r*x*g*g/4
        cross = (3*a-2*c)*V+k*r*(N-2*a*L+a*a-V/5)
        lower2 = (base+4*(c-a)**2+r*(3*L-2*N)+s*r*moved
                  +2*cross/3-V*(eps+norm/(30*eps))/3)
        return lower1+w*lower2

    def pair(V):
        height = test(V, 0, 0)
        Y = test(V, 0, 1)-height
        Z = test(V, 1, 0)-height
        return height, height**2-x*u/6*((Y*L+Z)**2+Y**2*(N-L**2))

    result = pair(start)
    if case and (w or eta):
        result += pair(end)
    return result


def run():
    paths, params = extract()
    total = 0
    for case, (path, group) in enumerate(zip(paths, params, strict=True)):
        allowed = set(path)-set("XYZ")
        data = {}
        for label in sorted(allowed):
            j = ord(label)-ord("a")
            samples = {ix: values(case, group[j], *(Q(k, d) for k, d in zip(ix, DEG)))
                       for ix in INDEX}
            data[j] = [coefficients({ix: samples[ix][k] for ix in INDEX})
                       for k in range(len(samples[INDEX[0]]))]
        total += audit(path, data, allowed)
    print("All variance intervals passed.", total, "strict signs.")


if __name__ == "__main__":
    run()


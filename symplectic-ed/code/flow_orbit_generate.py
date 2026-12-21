"""Regenerate the 8 U, 27 V, and 20 W orbit witnesses at p = 1009.

Python 3.15.2 and python-flint 0.9.0 were used for the recorded run.
By default compare the eleven generated Lean sources byte for byte.
Use --output-dir DIR to write a separate copy, and --display-selectors
to print the integer polynomials for the three separability proofs.

The only inputs are the rank-four mirror and symmetric affine packets.
They are read through mirror_route_check.py and check_joint_affine.py.
The printed cardinalities are degrees of selectors. The implication for
complex orbits is proved separately in Lean by the full root and Jacobian
checks and the transfer from residue points to independent diagonal data.
"""
from pathlib import Path
import argparse
import json
import sys
from flint import nmod_mat, fq_default_ctx, fmpz_mod_poly_ctx, fmpz_poly
import mirror_route_check as m
import check_joint_affine as joint
from mirror_route_check import P, poly, D
sys.set_int_max_str_digits(20000)
OUT = Path(__file__).resolve().parents[1] / "lean/SP03"
R = range(8)

# For reproducibility fix one orbit representative among the equivalent
# finite-field factors. The first two entries select the constant and linear
# coefficients of the input factor. The last chooses the sign of the square
# root by its constant coefficient in the original power basis.
REPRESENTATIVES = {
    "U": [(901,820,488), (779,912,273), (250,875,270), (460,264,474)],
    "W": [(808,959,159), (478,949,761), (506,628,596)],
    "V": [(831,942,482), (812,926,786), (212,64,342), (897,302,775)],
}

def minimal(k, a):
    """Multiply all distinct Frobenius conjugate factors of x - a."""
    v = [k.one()]
    z = a
    while True:
        v = [b-z*c for b,c in zip([k.zero()]+v,v+[k.zero()])]
        z = z**P
        if z==a:
            return poly([int(x.polynomial()[0]) for x in v])

def seeds(asymmetric=False, symmetric=False):
    source = joint if symmetric else m
    label = 'V' if symmetric else 'W' if asymmetric else 'U'
    keys = {(a,b) for a,b,_ in REPRESENTATIVES[label]}
    polys = {}
    for packet in json.loads(source.FILE.read_text())['ranks'][-1]:
        f = poly(packet["polynomial"])
        X, e = source.unpack(4,list(R),[poly(a) for a in packet["coordinates"]])
        for g, _ in f.factor()[1]:
            if asymmetric or symmetric:
                if source.support(g,e)[16] == 0:
                    continue
            elif any(h%g != 0 for h,_ in e[1::2]) or any(h%g == 0 for h,_ in e[::2]):
                continue
            key = int(g[0]), int(g[1])
            if key not in keys:
                continue
            assert key not in polys
            k = fq_default_ctx(modulus=fmpz_mod_poly_ctx(P)([int(x) for x in g]),fq_type='FQ_NMOD')
            alpha = k([int(c) for c in X[0][0]%g])
            polys[key] = (k,alpha,[[k([int(c) for c in x%g]) for x in row] for row in X])
    assert polys.keys() == keys
    # A common shift arranges that t^2 = X_00 + c generates the subfield
    # of index two, and t generates the entire residue field.
    for c in range(P):
        if all((a+c)**((P**(k.degree()//2)-1)//2)==-k.one() for k,a,_ in polys.values()):
            break
    else:
        raise RuntimeError("No common shift")
    print('shift',c)
    for v,w,z in REPRESENTATIVES[label]:
        k,a,X = polys[v,w]
        t = (a+c).sqrt()
        if int(t.polynomial()[0]) != z:
            t = -t
        assert int(t.polynomial()[0]) == z
        h = minimal(k,a+c)
        g = poly([int(h[i//2]) if i%2==0 else 0 for i in range(2*h.degree()+1)])
        d = k.degree()
        assert d == g.degree()
        def vec(y):
            return [int(y.polynomial()[i]) for i in range(d)]
        inv = nmod_mat([vec(t**i) for i in range(d)],P).inv()
        def convert(y):
            return poly([int(z) for z in (nmod_mat([vec(y)],P)*inv).entries()])
        A = [[convert(y) for y in row] for row in X]
        assert (A[0][0] + c - poly([0,0,1]))%g == 0
        source.residual(list(R),A,g)
        yield c,h,g,A


def pack(p):
    """Use ten bits per residue coefficient. Little endian throughout."""
    return sum(int(x) << (10*i) for i,x in enumerate(p))

def table(seq, width):
    a = [pack(x) for x in seq]
    assert len(a) == 64 and max(a) < 2**width
    return sum(x << (width*i) for i,x in enumerate(a))

def columns(A,g,width):
    """Invert the full derivative modulo g and supply quotient witnesses.

    The checker uses (input column, input row) order for its derivative.
    Reorder the inverse into ordinary row-major form for the Lean matrices.
    """
    r = range(64)
    J = [list(y) for y in zip(*m.jacobian(list(R), A))]
    V = [[poly([int(i==j)]) for j in r] for i in r]
    M = [row + v for row,v in zip(J,V)]
    for j in r:
        k = next(k for k in range(j,64) if M[k][j])
        M[j], M[k] = M[k], M[j]
        d, e, _ = M[j][j].xgcd(g)
        assert d.is_one()
        M[j] = [(x*e)%g for x in M[j]]
        for k in r:
            if k!=j and M[k][j]:
                c = M[k][j]
                M[k] = [(x-c*y)%g for x,y in zip(M[k],M[j])]
    for k in r:
        y = [M[j][64+k] for j in r]
        u = [sum(x*z for x,z in zip(row,y))-int(i==k) for i,row in enumerate(J)]
        yield table((y[8*j+i] for i in R for j in R),width), table((quotient(x,g) for x in u),width)

def quotient(x,g):
    q,r = divmod(-x,g)
    assert not r
    return q

def roots(A,g,c,width):
    """Certify vanishing and units for the free sign and stabilizer tests."""
    def normal(i,j):
        v = j^4
        return m.s(v)*(D[i]*A[i][v] - sum(A[k][i]*A[k][v] for k in R))
    def residual(i,j):
        return sum(m.s(k)*A[k][i]*A[k^4][j] for k in R) - m.s(i)*int((i^4)==j) + normal(i,j)+normal(j,i)
    q = table((quotient(residual(i,j),g) for i in R for j in R),width)
    b = [poly([]) for _ in range(64)]
    r = list(b)
    for j in (1,2,3):
        d,b[j],r[j]=A[0][j].xgcd(g)
        assert d.is_one()
    if c==8:
        d,b[5],r[5] = A[0][5].xgcd(g)
        assert d.is_one()
    if c==2:
        for j,sgn in [(0,-1),(8,1)]:
            d,b[j],r[j] = (A[0][1]+sgn*A[1][0]).xgcd(g)
            assert d.is_one()
    w = quotient(A[0][0]+c-poly([0,0,1]),g)
    return q,table(b,width),table(r,width),pack(w)

def display_selectors(factors):
    """Compute the integer identity H*L + H'*R = 1 + 1009*Q."""
    h = fmpz_poly([1])
    for f in factors:
        h *= fmpz_poly([int(x) for x in f])
    z = poly([int(x) for x in h])
    d, a, b = z.xgcd(z.derivative())
    assert d.is_one()
    l = fmpz_poly([int(x) for x in a])
    r = fmpz_poly([int(x) for x in b])
    q, rem = divmod(h*l + h.derivative()*r - 1, P)
    assert not rem
    for name, polynomial in zip("HLRQ", (h,l,r,q)):
        print(name, polynomial)


def arr(seq):
    return '#[\n' + ',\n'.join(map(str,seq)) + ']'

def generate(i,c,h,g,A,asymmetric,symmetric):
    width = 280 if asymmetric else 60
    name = "Asymmetric.Family" if asymmetric else "Family"
    tag = "FlowOrbitW" if asymmetric else "FlowOrbitFamily"
    check = "FlowOrbitAsymmetric" if asymmetric else "FlowOrbitMatrix"
    arg = ""
    if symmetric:
        name = "Symmetric.Family"
        tag = "FlowOrbitV"
        check = "FlowOrbitSymmetric"
        width = 10*g.degree()
        arg = f" {g.degree()}"
    n = 1 + width//10
    assert c == (8 if symmetric else 2 if asymmetric else 20)
    x = table((x for row in A for x in row),width)
    q,b,r,w = roots(A,g,c,width)
    B,Q = zip(*columns(A,g,width))
    lean = f"""module
public import SP03.{check}

/-! Generated by code/flow_orbit_generate.py. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit.FlowOrbit.{name}{i}
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000

def modulus := read {n} {pack(g)}
def point : ℕ := {x}
def B : Array ℕ := {arr(B)}
def Q : Array ℕ := {arr(Q)}
theorem check_point : seedTest{arg} modulus point {q} {b} {r} {w} = true := by decide +kernel
theorem check_inv : invTest{arg} modulus point B Q = true := by decide +kernel
theorem checked {{K : Type}} [Field K] [CharP K 1009] (t : K)
    (h : val t {n} {pack(g)} = 0) : Seed (tableK{arg} t point) (t^2) :=
  seed_ok{arg} (show Valid t modulus 0 by rw [← h]; exact read_ok t _ _) check_point check_inv
end SP03.Triple.FourSplit.FlowOrbit.{name}{i}
"""
    # Split the longest inverses by the first index. A single kernel
    # reduction of all 64 columns can keep tens of millions of intermediate
    # terms alive at once when several field extensions are built in parallel.
    if width >= 280:
        parts = [
            f"def row (i : Ix) : Bool := all fun j => colTest{arg} modulus point i j",
            "  (B[8*idx i+idx j]?.getD 0) (Q[8*idx i+idx j]?.getD 0)"]
        for k in range(8):
            side = "inl" if k < 4 else "inr"
            parts.append(f"theorem row{k} : row (.{side} {k%4}) = true := by decide +kernel")
        parts.append(f"theorem check_inv : invTest{arg} modulus point B Q = true := by")
        parts.append("  change all row = true")
        parts.append("  simp only [all,Bool.and_eq_true,row0,row1,row2,row3,row4,row5,row6,row7,and_self]")
        lean = lean.replace(f"theorem check_inv : invTest{arg} modulus point B Q = true := by decide +kernel",
                            "\n".join(parts))
    return f"{tag}{i}.lean", lean

if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output-dir',type=Path,help="write files in this directory (default checks tracked sources only)")
    p.add_argument('--display-selectors', action='store_true',
                   help="print separability witnesses in integer polynomial arithmetic")
    opt = p.parse_args()
    if opt.output_dir is not None:
        opt.output_dir.mkdir(exist_ok=True, parents=True)
    for asymmetric,symmetric in [(False,False),(True,False),(False,True)]:
        factors = []
        for i,(c,h,g,A) in enumerate(seeds(asymmetric,symmetric)):
            factors.append(h)
            filename,content = generate(i,c,h,g,A,asymmetric,symmetric)
            if opt.output_dir is None:
                if (OUT/filename).read_text() != content:
                    raise ValueError(f"{filename} differs")
            else:
                (opt.output_dir/filename).write_text(content)
            print(filename,h,pack(g))
        if opt.display_selectors:
            display_selectors(factors)


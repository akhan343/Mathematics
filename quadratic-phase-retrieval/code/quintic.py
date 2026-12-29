"""Exact elimination and sparse-branch identities, independent of the Lean proof."""
import sympy as sp

p,q,r = sp.symbols('p q r')
a,d,e,f,u,v,w,j,k,s = sp.symbols('a d e f u v w j k s')
y3 = 2*p-q-2
y4 = p**2-4*p+2*q-r+2
y5 = -3*p**2+2*p*q+6*p-4*q+2*r-2
F = y5+p*y4+q*y3+r*(2-p)
G = p*y5+q*y4+r*y3
expected = [9*p**7-22*p**6-6*p**5+78*p**4-148*p**3+168*p**2-104*p+24,
            -8*p**8+64*p**7-233*p**6+502*p**5-681*p**4+572*p**3-276*p**2+64*p-4]


def verify():
    print('SymPy', sp.__version__)
    for branch,(root,mul) in enumerate([(0,2),(sp.solve(y5,r)[0],2*p-2)]):
        A = sp.expand(F.subs(r,root))
        B = sp.expand((G+mul*F).subs(r,root))
        J,K = A.coeff(q,1), A.coeff(q,0)
        D,E = B.coeff(q,1), B.coeff(q,0)
        R = sp.expand(D**2*K-D*J*E-E**2)
        if R != expected[branch] or sp.expand(D**2*A+(D*q-D*J-E)*B-R) != 0:
            raise ArithmeticError("resultant")
        if not R.subs(p,0) or not R.subs(p,2):
            raise ArithmeticError("exceptional root")
        print("branch",branch+1,"polynomial",R)
        print("values at 0 and 2",R.subs(p,0),R.subs(p,2))

    eq = [None,a+u+s,d+2*a*u+v,e+d*u+a*v+w,
          f+e*u+d*v+a*w+j,f*u+e*v+d*w+a*j+k,
          f*v+e*w+d*j+a*k,f*w+e*j+d*k,None,f*k+s*(f*j+e*k)]
    matrix = sp.Matrix([[f*(f-j-s*w),f*(-w-s*v),f*(-v-s*u)+s*k],
                       [k-2*f*u,j-f,w],[-f*v,k-f*u,j-f]])
    rhs = sp.Matrix([eq[9]-f*eq[5]+f**2*eq[1]-s*f*eq[4],eq[6]-f*eq[2],eq[7]-f*eq[3]])
    if any(sp.expand(x) for x in matrix*sp.Matrix([a,d,e])-rhs):
        raise ArithmeticError("minor")
    sparse = {a:0,d:0,e:0,u:-s,v:0,w:0,j:-f,k:s*f}
    det = matrix.subs(sparse).subs(s,0).det()
    stop = sp.factor(((d+s**3+s**2*f)*(v+s**3+s**2*j+s*k)).subs(sparse))
    if det != 8*f**4 or stop != s**5*(f+s):
        raise ArithmeticError("sparse branch")
    print("sparse determinant",det,"and normalized product",stop)
    print("All symbolic identities passed. Uniformity is proved in QuinticCompact.lean.")


if __name__=="__main__":
    verify()


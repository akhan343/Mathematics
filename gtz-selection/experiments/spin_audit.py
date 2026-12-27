"""Independent rational audit of spin.tex by grid interpolation.

Imports normalized Bernstein arithmetic from interval_check.py. No
coefficient arrays or polynomial arithmetic from the Lean generators are
used. The two subdivision strings are the certificate under review.
"""
import ast
from collections import Counter
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from interval_check import INDEX, DEG, Q, coefficients, subdivide, verify

def moments(x,p,l,n,corrected):
    """Generate all scalar tests at one rational point, using u instead of y."""
    s=Q(31,33) if corrected else Q(10,11)
    L=3*l
    m=L*p
    u=m*(1-x)
    N=L**2+(6-L)*(L-m)*n
    c=(9+3*s*x-2*s*u)/8
    M=Q(13,4)-2*u/3
    z=x-u/6
    r=s*u
    # Constant part of the original cubic and corrected determinant.
    b=18-6*s*(3*x+u)+9*(s*z)**2-4*c**2
    if not corrected:
        b-=(s*z)**3
    h=(b-3*s*r/4*(x+2*u/3)+3*r*L*(1+s*x/4)-2*r*N
       +2*m/3*(c**2-r*c+3*s*r/8*(x+2*u/3)+(r-2*c)*L+N)
       +4*r/3*(N-m*L-c*(L-m)))
    Y=s*(2*m-r)
    Z=-s*(3*r+m*(r+2*c))

    def test(h0,z0):
        return (h0,h0**2-x*u/6*((Y*L+z0)**2+Y**2*(N-L**2)))

    out=[test(h,Z)]
    if corrected:
        return out
    eta=Q(11,50)
    H1=h+2*eta/3*(2*(Q(36,5)+M-6*c-r*L-m*(L-c-r/2))-eta*(6-m))
    out.append(test(H1,Z-2*eta*m*s))
    c0=Q(6,5)
    slope=2*(3*c0-2*c-7*r/10)/3
    change=s**3*u*(108*x*x-36*x*u-5*u*u)/216
    tilt=2*s**3*u*(x-u/2)/3
    A=b+change+4*(c-c0)**2+r*(3*L-2*N+s*m*x+Q(7,3)*(N-2*c0*L+c0*c0))
    D=r*(-7*(L-c0)+63*r/10+315*s*x/4)
    for w,e,v in [('0','0','1/2'),('2/5','0','3/4'),('13/20','0','7/10'),
                  ('1','0','13/20'),('3/2','3/200','63/100'),('2','7/200','3/5'),
                  ('3','1/20','14/25'),('6','9/100','1/2'),('36','1/10','9/20')]:
        w,e,v=Q(w),Q(e),Q(v)
        Zp=Z-(1+w)*tilt-2*w*s*m*r
        h0=h+change+w*(A+e*(L-c0)**2)
        h1=h0+w*M*(slope-e-(30*v*v+M+D)/(90*v))
        out.append(test(h0,Zp)+test(h1,Zp))
    return out

def intercepts(corrected=False):
    samples={index:moments(*(Q(k,d) for k,d in zip(index,DEG)),corrected)
             for index in INDEX}
    for test,row in enumerate(samples[INDEX[0]]):
        yield [coefficients({index:samples[index][test][i] for index in INDEX})
               for i in range(len(row))]

def extract():
    # Read only literal path data, never evaluate generator statements.
    tree=ast.parse(Path(__file__).with_name('spin_blend.py').read_text())
    for assignment in tree.body:
        if isinstance(assignment,ast.Assign) and assignment.targets[0].id=='trees':
            return ast.literal_eval(assignment.value)
    raise ValueError('certificate strings missing')

def audit(path,answers,allowed):
    seq=iter(path)
    hist=Counter()
    counts=0
    lower=Q(10**12)
    def search(steps):
        nonlocal counts,lower
        token=next(seq)
        if token in 'XYZ':
            for side in (0,1):
                search(steps+[('XYZ'.index(token),side)])
            return
        if token not in allowed:
            raise ValueError(f'inapplicable test {token}')
        k=ord(token)-ord('a')
        hist[k]+=1
        for den,data in answers[k]:
            for axis,side in steps:
                data=subdivide(data,axis)[side]
                den<<=DEG[axis]
            bound=Q(min(data.values()),den)
            if bound<=0:
                raise ValueError((steps,token,bound))
            lower=min(lower,bound)
            counts+=len(data)
    search([])
    if next(seq,None) is not None:
        raise ValueError('trailing data')
    print('Boxes',sum(hist.values()),'coefficients',counts,'minimum',lower)
    return counts

if __name__=='__main__':
    high,low=extract()
    answers=list(intercepts())
    audit(high,answers,'ab')
    audit(low,answers,'acdefghijk')
    for den,data in next(intercepts(True)):
        boxes,lower=verify(den,data)
        print('Corrected cubic, cyclic subdivision boxes',boxes,'minimum',lower)


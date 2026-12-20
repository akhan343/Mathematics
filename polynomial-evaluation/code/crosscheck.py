"""Independent coefficient/derivative audit by point evaluation and reverse differentiation.

This diagnostic directly evaluates the six gates, including the octic product.
Interpolation at 33 points modulo 1,000,000,007 checks verify.py's integer
coefficient and derivative arrays after reduction. The bounds themselves are
proved over the integers in verify.py, never inferred from this modular audit.
"""
import json
import verify as main

P = 1_000_000_007

def scalar(x, kind, w):
    # Interpolate a,b,c,d by a-c=1, a+c=u, b+d=v, ad+bc=t.
    u,v,t = w[:3]
    a=(u+1)*pow(2,-1,P)%P
    c=(a-1)%P
    b=(a*v-t)%P
    d=(v-b)%P
    xx=x*x%P
    h=xx*xx%P
    H=((h+a*xx+b*x)*(h+c*xx+d*x)-a*c*h-b*d*xx)%P
    regs=[1,x,xx,h,H]
    dim=3
    tape=[]
    for i,j in {0:[(3,4),(3,5),(6,6)],1:[(3,4),(4,5),(5,6)],
                2:[(3,4),(5,5),(4,6)]}[kind]:
        l,r=dim,dim+i-1
        dim=r+j-1
        f=(regs[i]+sum(y*z for y,z in zip(regs[1:i],w[l:r])))%P
        g=(regs[j]+sum(y*z for y,z in zip(regs[1:j],w[r:dim])))%P
        tape.append(((i,l,g),(j,r,f)))
        regs.append(f*g%P)
    if dim!=24:
        raise ValueError("bad shape")
    grad=[0]*27
    adj=[0]*4+w[24:]+[1]
    y=sum(a*b for a,b in zip(adj,regs))%P
    grad[24:]=regs[4:7]
    for row in reversed(tape):
        dy=adj.pop()
        for i,pos,k in row:
            v=dy*k%P
            adj[i]=(adj[i]+v)%P
            for m in range(1,i):
                grad[pos+m-1]=v*regs[m]%P
                adj[m]=(adj[m]+v*w[pos+m-1])%P
    grad[:3]=[adj[4]*pow(x,n,P)%P for n in (6,5,3)]
    return [y]+grad

def transform(Y):
    # Newton divided differences on consecutive integers, then ordinary powers.
    out=[[0]*28 for _ in Y]
    basis=[1]
    for i in range(33):
        for r,weight in enumerate(basis):
            out[r]=[(x+weight*z)%P for x,z in zip(out[r],Y[0])]
        basis=[(a-i*b)%P for a,b in zip([0]+basis,basis+[0])]
        u=pow(i+1,-1,P)
        Y=[[(a-b)*u%P for a,b in zip(t,s)] for t,s in zip(Y[1:],Y)]
    return out

def test(record):
    j,s,k,z=record
    w=[v*pow(2,-160,P)%P for v in z]
    C=transform([scalar(x,k,w) for x in range(33)])
    if j==31:
        y=[(x-pow(32,-1,P))%P for x in range(33)]
        goal=transform([[(pow(x,32,P)+pow(x,31,P))%P]*28 for x in y])
    else:
        goal=[[(i==32)+s*(i==j)] for i in range(33)]
    b,J,d=main.data(j,s,k,z)
    for i in [31,32]:
        if C[i]!=[i==32]+[0]*27:
            raise ValueError("coefficient normalization")
    for i,row,y in zip([3,*range(5,31)],J,b):
        if (d*(C[i][0]-goal[i][0])-y)%P or any(
                (d*a-u)%P for a,u in zip(C[i][1:],row)):
            raise ValueError((j,s,k,i))

def main_check():
    records=json.loads(main.CERT.read_text())
    if len(records)!=41:
        raise ValueError("case count")
    for item in records:
        test(item)
    print("41 coefficient maps and 41 Jacobians agree modulo",P)
    print("Direct six-product evaluation, reverse derivatives and 33-point interpolation.")
    j,s,k,z=records[0]
    for bad in ((j,s,k,[0]*27),(j,s,k,[z[0]+main.D]+z[1:]),(j,s,3,z)):
        try:
            main.verify_one(*bad)
        except ArithmeticError as e:
            print("Rejected corrupted input:",e)
        else:
            raise ValueError("unexpected acceptance")

if __name__=="__main__":
    main_check()

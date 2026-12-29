"""Check the nine families of composite cubic certificates using Python integers.

No graph search or Lean source generator is imported here. The individual
minors in the jobs lists are separate inputs to cell_batches.py --verify.
"""
import json
from math import comb
from pathlib import Path

src = Path('certificates/graphs')


def check(claim):
    if not claim:
        raise ValueError('invalid graph certificate')


def order(row):
    k,r,h,z,f,y,a,b,c,d,e,v,w = row
    n = k+r+h+z
    rows = k*r*h if h else (k*r*(2*z+k+r-2)//2 if r else comb(n,3)-comb(z,3))
    capacity = (3*n-8)*f+(2*n+k-6)*y+k*(3*a+b+2*c)+r*(3*d+2*e)+h*(3*v+2*w)
    return min(rows, capacity)


def verify(g):
    first = g < 9
    k = g if first else g-5
    H = 81*k
    dx,dy = (3*k*(3*k-2),9*k) if first else (3*k*(3*k-8),36*k)
    jobs = [tuple(map(int,z.split())) for z in (src/f'jobs{g}.txt').read_text().splitlines()]
    check(jobs == sorted(set(jobs)) and all(len(q)==13 and q[0]==k and min(q)>=0 for q in jobs))
    data = json.loads((src/f'data{g}.json').read_text())
    used, endpoints = set(),set()

    def get(i):
        check(type(i) is int and 0 <= i < len(jobs))
        used.add(i)
        return jobs[i]

    def endpoint(j,side):
        a,y,m = (1+9*comb(j+1,2), j+1, 9*j+5) if first else (9*comb(j,2)+4*j,4*j,9*j+1)
        n = m+k
        l = (9*n*n-3*n+10)//162
        u = (comb(n,3) if side else l*(3*n-8))-comb(m,3)
        check(a*(3*m-8)+y*(m-2)==comb(m,3))
        return m,l+side-a-y,y,a,0,u

    def curve_at(q,t):
        m,x,y,a,b,u,da,du = q
        return (m+t*H,x+t*dx,y+t*dy,a+t*da+comb(t,2)*729*k*k,b,u+t*du+comb(t,2)*k*H*H)

    for vec,pred,direct,seed,base,repeat,flag in data:
        check(len(vec)==8 and all(type(i) is int and i>=0 for i in vec))
        check(0<=pred<len(data) and flag in [0,1,2] and direct>=-1)
        if flag:
            j = vec[0]//9
            for t in range(3):
                check(curve_at(vec,t)==endpoint(j+9*k*t,flag-1))
            endpoints.add((j,flag-1))
        m,x,y,a,b,u,da,du = vec
        if direct>=0:
            row = get(direct)
            check(row==(k,0,0,m,x,y,a,b,0,0,0,0,0) and order(row)>=u)
            m,x,y,a,b,u = curve_at(vec,1)
            da,du = da+729*k*k,du+k*H*H
        M,X,Y,A,B,U,DA,DU = data[pred][0]
        cell = get(seed)
        _,r,h,z,f,q,a1,b1,c,d,e,v,w = cell
        check(h==v==w==0 and r>0 and m==M+r and x==X+f and y==Y+q)
        check(c<=B and b==B-c+b1)

        def packet(plan):
            length = i1 = i2 = i3 = 0
            for idx,times in plan:
                check(type(times) is int and times>=0)
                t = get(idx)
                _,R,l,Z,F,Q,aa,bb,cc,dd,ee,V,W = t
                check(r==R and l>0 and Z==F==Q==bb==cc==0 and V==f and W==q)
                check(order(t)==k*r*l)
                length+=times*l
                i1+=times*aa
                i2+=times*dd
                i3+=times*ee
            return length,i1,i2,i3

        L,I,J,K = packet(base)
        T,P,Q,R = packet(repeat)
        check((z+L,d+J,e+K)==(M,X,Y) and (T,Q,R)==(H,dx,dy))
        check(u+3*k*max(0,A+c+a1+I-a)<=U+order(cell)+k*r*L)
        check(du+3*k*max(0,DA+P-da)<=DU+k*r*T)
    j0 = int(k==4 or not first)
    check(used==set(range(len(jobs))))
    check(endpoints=={(j,s) for j in range(j0,j0+9*k) for s in range(2)})
    print(g, k, len(data), len(endpoints), len(jobs), max(map(order,jobs)))
    return len(data),set(jobs)


if __name__ == '__main__':
    print('group width curves endpoints cells largest')
    all_jobs, count = set(),0
    for group in range(4,13):
        n, js = verify(group)
        count+=n
        all_jobs.update(js)
    print('verified',count,'curves,',len(all_jobs),'distinct cells')


"""High precision diagnostics for both rounded examples and starting matrices.
Exact proofs are in Lean, with integer replays in exact.py and replay.py."""
from mpmath import mp
from itertools import combinations,product
from pathlib import Path
from ast import literal_eval
from twodelete import A
mp.dps=90
def load(name):
    return [[mp.mpf(x) for x in l.split()] for l in Path(name).read_text().splitlines()]
def diagnostics(M,N):
    for B in M,M*M:
        print('minima',*[mp.nstr(min(mp.det(mp.matrix([[B[i,j] for j in I] for i in I]))
            for I in combinations(range(M.rows),k)),25) for k in range(1,M.rows+1)])
    for B in M,N:
        z=min(mp.eig(B,left=False,right=False),key=lambda z:z.real)
        print('leftmost',mp.nstr(z,45))

four=load('smallD.txt')
# Recover a simple scaling by an integer search on three small row weights
# and one large last weight. A strict H3 sign is independently checked in Lean.
for p,q,r,w in product(range(1,5),range(1,5),range(1,5),range(1000,5001,1000)):
    D=mp.diag([p,q,r,w])
    M=D*mp.matrix(four)
    a=sum(M[i,i] for i in range(4))
    b,c=[sum(mp.det(mp.matrix([[M[i,j] for j in I] for i in I]))
             for I in combinations(range(4),k)) for k in (2,3)]
    if a*b*c-c*c-a*a*mp.det(M)<0:
        print('unstable scaling found',p,q,r,w)
        if (p,q,r,w)==(1,4,3,4000):break
else:raise ArithmeticError('weight search failure')
rows=load('scaling-4.txt')
M=mp.matrix(rows[:4])
print('scaling start')
diagnostics(M,mp.diag(rows[-1])*M)
print('F and DF')
diagnostics(mp.matrix(four),D*mp.matrix(four))
row=next(l for l in open('logs/twodelete.txt') if l.startswith('Floating candidate'))
G=mp.matrix(literal_eval(row.split('candidate ')[1]))
print('compression start')
diagnostics(G,G[:3,:3])
print('G and G123')
diagnostics(mp.matrix(A),mp.matrix(A)[:3,:3])

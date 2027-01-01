"""Leibniz determinants. No third-party libraries, no floating point."""
from itertools import combinations
from pathlib import Path
from twodelete import A as five, det_principal

four = [list(map(int,line.split())) for line in Path('smallD.txt').read_text().splitlines()]
weights = [1,4,3,4000]
omit = [[row[j] for j in (0,1,3,4)] for i,row in enumerate(five) if i!=2]

def square(A):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*A)] for row in A]

def verify(M,label):
    result=[1]
    mins=[]
    for k in range(1,len(M)+1):
        values={''.join(str(i+1) for i in I):det_principal(M,I)
                for I in combinations(range(len(M)),k)}
        print(label,values)
        mins.append(min(values.values()))
        if mins[-1]<=0: raise ValueError('nonpositive minor')
        result.append(sum(values.values()))
    print(label,'minima',mins,'polynomial',result)
    return result

for A,label in [(four,'F'),(five,'G'),(omit,'G-3')]:
    verify(A,label)
    verify(square(A),label+'^2')

for A,label in [([[w*x for x in r] for w,r in zip(weights,four)],'DF'),
                ([r[:3] for r in five[:3]],'G123')]:
    for t in [0,1]:
        _,a,b,c,*tail=verify([[x+t*(i==j) for j,x in enumerate(row)]
                              for i,row in enumerate(A)],label+'+'+str(t)+'I')
        H=a*b-c if not tail else a*b*c-c*c-a*a*tail[0]
        print(label,t,'H',H)
        if (1-2*t)*H>=0: raise ValueError('bad endpoint sign')

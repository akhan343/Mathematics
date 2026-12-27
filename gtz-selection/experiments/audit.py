"""Adversarial replay. Rebuild the data and exact bounds without the generator."""
from fractions import Fraction
from copy import deepcopy
import json
from pathlib import Path
from verify import check, determinant, pencil, psd, require, subsets

def original():
    A=[[0,1,0],[1,-1,-1],[1,-1,1],[1,0,0],[5,5,-7],[5,5,7],
       [4,-7,-8],[4,-7,8],[7,-4,-8]]
    G=[[1,0,0,0],[0,1,0,0],[1,1,1,0],[2,2,-1,0],[1,1,3,0],
       [1,-2,0,1],[2,-4,0,-1],[1,-2,0,3]]
    def row(n,i):
        return [int(k==i) for k in range(n)]
    p=[[1,0],[0,1],[1,1]]
    return dict(hyper83=A[:8],hyper93=A,glue84=G,glue94=G+[[3,-6,0,1]],
        simplex83=[row(3,j) if j<3 else [1,1,1] for j in range(4)]*2,
        graph126=[row(3,i)+row(3,j) for i in range(3) for j in range(3)]+
                 [row(6,i) for i in range(3)],
        binary128=[p[(k//2)%3]+[int(k//2==j)*(-1)**k for j in range(6)] for k in range(12)],
        three94=[[1]+[int(i==j)*t for j in range(3)] for i in range(3) for t in (-3,1,2)],
        five105=[[1,u,v,0,0] if i==0 else [1,0,0,u,v] for i in range(2)
                 for u,v in [(-2,2),(-1,-1),(0,-2),(1,-1),(2,2)]])

def run():
    folder=Path(__file__).resolve().parents[1]/'certificates'
    for name,A in original().items():
        data=json.loads((folder/(name+'.json')).read_text())
        require(data['A']==A,'wrong fixture')
        report=check(data)
        n,r=len(A),len(A[0])
        lo,hi=map(Fraction,(data['lower'],data['upper']))
        # Reconstruct the lower / upper decisions by principal minors alone.
        below=ties=feasible=0
        for I in subsets(n,r):
            feasible+=int(psd(pencil(A,I,lo)))
            M=pencil(A,I,hi)
            if not psd(M):
                below+=1
            else:
                require(determinant(M)==0,'upper bound fails')
                ties+=1
        require(feasible>0 and ties==report['upper_ties'],'wrong endpoint count')
        print(name,'lower_accept',feasible,'upper_below',below,'upper_equal',ties)
    clean=json.loads((folder/'simplex83.json').read_text())
    def bad(label,change):
        trial=deepcopy(clean)
        change(trial)
        try:
            check(trial)
        except ValueError as err:
            print('rejected',label,'-',err)
        else:
            raise RuntimeError('accepted corrupt '+label)
    bad('omission',lambda t:t['probes'].pop())
    bad('duplicate',lambda t:t['probes'].__setitem__(-1,t['probes'][0]))
    bad('zero vector',lambda t:t['probes'][0].__setitem__(1,[0,0,0]))
    bad('false strict claim',lambda t:t.update(kind='strict'))
    bad('rank loss',lambda t:t.update(A=[[a,b,0] for a,b,c in t['A']]))
    bad('lower bound too high',lambda t:t.update(lower='11/10',upper='2'))
    bad('wrong vector',lambda t:t['probes'][0].__setitem__(1,[1,0,0]))
    # A strict failure of maxvol alone at rank 2.
    A=[[10,0],[0,10],[9,9],[9,9]]
    I=max(subsets(4,2),key=lambda s:abs(determinant([A[i] for i in s])))
    require(I==(0,1) and not psd(pencil(A,I,1)),'maxvol witness')
    require(psd(pencil(A,(0,2),1)),'missing good pair')
    print('maxvol fails, alternative passes at n=4 r=2')
    # Equal-norm tight frame, normalized by 1/sqrt(1682).
    A=[[21,20,0],[21,-20,0],[0,21,20],[0,21,-20],[20,0,21],[-20,0,21]]
    require(all(sum(a*a for a in row)==841 for row in A),'row lengths')
    require(all(sum(x[i]*x[j] for x in A)==1682*(i==j)
                for i in range(3) for j in range(3)), 'isometry')
    volumes={I:abs(determinant([A[i] for i in I])) for I in subsets(6,3)}
    top=max(volumes.values())
    winners=[I for I,d in volumes.items() if d==top]
    passes=[I for I in volumes if psd(pencil(A,I,1))]
    require(len(winners)==6 and top==17640, 'maxvol enumeration')
    require(not set(winners).intersection(passes) and (0,2,4) in passes,'maxvol separation')
    print('equal lengths, n=6 r=3, max |det| before scaling',top,
          'winners',winners,'GTZ passes',passes)

if __name__=='__main__':
    run()

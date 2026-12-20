"""Consistency checks on stored records. Run reproduce.sh full for fresh exponential sums."""
from math import factorial, gcd
from pathlib import Path
import re
from structures import root,cert,q,need,maxpairs,read,pairs,gram_parity,deficit
from verify_colbrook import P,R,reconstruct

if not __debug__: raise RuntimeError('Run with assertions enabled')
logs=root/'logs'
for n in range(1,37):
    assert P*R*q(n)>2*factorial(n)
    for val in [-factorial(n),-q(n),0,q(n),factorial(n)]:
        x=val*2**(n-1)
        assert reconstruct(n,x%P,x%R)==val
assert 2*factorial(35)>P*R
assert gcd(P,R)==1 and 36**12<2**63 and 13*2**35*2**64<2**103
assert 21**14<2**63 and 2*factorial(42)<2**192
print('PASS CRT endpoint tests and intermediate bounds through 36, shifted subset bounds through 42')

for n in range(1,1025):
    k=(n+1).bit_length()-1
    H=max(2**(k+1)-1-2**h for h in range(k+1) if 2**(k+1)-1-2**h<=n)
    assert H==n-need(n) and (n-deficit(n)).bit_count()==k
    assert H>=n-2*(H//2)
    assert q(n+1)==q(n)*(1 if ((n+2)&(n+1))==0 else 2)
    if H%2==0: assert H==n==2**(k+1)-2
print('PASS transitions and binary formulas through 1024')

full=(logs/'full.txt').read_text()
matches=re.findall(r'^PASS certificates/((?:max|lift|new)\d+\.txt) n=(\d+) pairs=(\d+) states=(\d+) limbs=0,0,(\d+)$',full,re.M)
paths=[p for g in ('max*.txt','lift*.txt','new*.txt') for p in cert.glob(g)]
assert len(paths)==len(matches)==51 and {p.name for p in paths}=={t[0] for t in matches}
for name,N,T,S,V in matches:
    n,t,s,v=map(int,[N,T,S,V])
    A=read(cert/name)
    assert v==q(n) and s==3**t*2**(n-2*t) and len(A)==n
    if name.startswith('max'):
        assert t==pairs(A)==maxpairs(n) and all(A[2*i]==A[2*i+1] for i in range(t))
print('PASS 51 complete shifted-sum records and maximality of the 40 paired witnesses')
for label in ('seed34','path36'):
    n,t,a,b=map(int,(logs/(label+'.txt')).read_text().split())
    vals=list(map(int,(cert/(label+'.txt')).read_text().split()))
    assert vals[:2]==[n,t] and len(vals)==2+n*n and set(vals[2:])<={1,-1}
    assert reconstruct(n,a,b)==t
    assert gram_parity([vals[2+i*n:2+(i+1)*n] for i in range(n)])==t//q(n)%2
    print('PASS',label,'full-matrix residue reconstruction and parity',t)
assert 'PASS discovery replay' in (logs/'replay.txt').read_text()
assert 'PASS quick' in (logs/'quick.txt').read_text() and 'PASS full' in full
assert 'Checked 587 declarations in 20 AC11 modules.' in (logs/'axioms.txt').read_text()
assert 'Build completed successfully' in (logs/'standalone.txt').read_text()
for path in (root/'lean').rglob('*.lean'):
    assert not re.search(r'\b(?:sorry|admit|native_decide|axiom)\b',path.read_text())
for path in root.glob('*.md'):
    for link in re.findall(r'\]\(([^)]*)\)',path.read_text()):
        if not link.startswith(('https://','http://','#')):
            assert (root/link.split('#')[0]).exists(),(path,link)
print('PASS source scan, stored build and replay markers and local document links')

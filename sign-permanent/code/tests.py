"""Reject malformed inputs and corrupt positive claims with independent checkers."""
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
from pathlib import Path
from structures import cert, read, polar, q, need, pairs, gram_parity
from itertools import product

def test(exe):
    with TemporaryDirectory() as d:
        p=Path(d)/'w.txt'
        A=read(cert/'max8.txt')
        p.write_text((cert/'max8.txt').read_text())
        assert sp.run([exe,str(p)],capture_output=True).returncode==0
        for bad in ['2 2\n1 1 0 1','1 1\n1 1','3 2\n1 1','3 6\n'+'1 '*9,'0 1\n']:
            p.write_text(bad)
            assert sp.run([exe,str(p)],capture_output=True).returncode==2
        for i in range(8):
            A[0][i]*=-1
            if polar(A)!=q(8): break
            A[0][i]*=-1
        else: raise AssertionError('no effective corruption')
        p.write_text('8 32\n'+' '.join(str(a) for r in A for a in r))
        assert sp.run([exe,str(p)],capture_output=True).returncode==1
    print('PASS positive control, malformed files, wrong header and changed entry')
    for n in range(1,5):
        # Dephase so the initial row and column are +1. This preserves
        # absolute permanent, valuation and pairs up to signs.
        cnt=hit=0
        for y in product((-1,1),repeat=(n-1)**2):
            A=[[1]*n]+[[1]+list(y[i:i+n-1]) for i in range(0,len(y),max(1,n-1))]
            p=abs(polar(A))
            assert p%q(n)==0
            assert gram_parity(A)==(p//q(n))%2
            if (p//q(n))%2: assert 2*pairs(A)+need(n)<=n
            cnt+=1;hit+=p==q(n)
        print(f'PASS dephased n={n} arrays={cnt} hits={hit}')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run with assertions enabled')
    test(sys.argv[1])

"""Construct and solve the grade-zero quartic coefficient equations."""
import argparse
from pathlib import Path
import os
import subprocess
import sys
from tempfile import TemporaryDirectory

import numpy as np

from sym_flag_power import ACTIVE
from sym_flag_solve import P, ROOT, read_table, require, positions, bygrade, grade, cat


def frames():
    src = (ROOT/'SymBoundaryData.lean').read_text()

    def mats(n):
        return np.array([[(x>>(10*j))&1023 for j in range(64)]
                         for x in read_table(src,n,32)],dtype=np.int64).reshape(32,8,8)
    return mats('B'), mats('C'), [divmod(c,32) for c in read_table(src,'cols',528)]


def tracecoeff(t):
    b,c,cols = frames()

    def terms(u,v):
        return np.array([(u[i]@v[j]+(u[j]@v[i] if i!=j else 0))%P for i,j in cols])

    right = terms(b,b)
    left = (terms(b,c)+terms(c,b))%P if t else right
    # The mixed trace is doubled to give homogeneous blocks under transpose.
    u = left.reshape(528,64)
    v = right.transpose((0,2,1)).reshape(528,64)
    q = u@v.T % P
    tags = np.asarray(list(map(grade,cols)))
    require(not q[tags[:,None]!=tags].any(),'off-grade trace')
    return u,v,q


def inputs(t):
    cols = frames()[2]
    src = (ROOT/'SymBoundaryData.lean').read_text()
    rem = read_table(src,'rem'+str(t),128)
    pivot = np.hstack((np.eye(128,dtype=np.int64),
        np.array([[(r>>(10*j))&1023 for j in range(400)] for r in rem])))
    tags = np.array(list(map(grade,cols)))
    require(not pivot[tags[:128,None]!=tags].any(),'pivot support')
    words = (ROOT/'SymBoundaryWords.lean').read_text()
    packet = read_table(words.split(f'namespace Test{t}\n')[1].split(f'end Test{t}')[0],
                        'words3',42)
    cubic = []
    for i in range(430):
        w = (packet[i//64]>>(20*(i%64)))%1048576
        cubic.append((w%32,)+cols[128+w//32])
    require(not any(map(grade,cubic)), 'cubic support')
    return cols,tags,pivot,cubic


def generate(folder,t,exe):
    label = ('nil','polar')[t]
    cols,tags,pivot,cubic = inputs(t)
    z = [np.load(folder/(label+str(d)+'edge.npz')) for d in (13,7)]
    H = np.concatenate([x['coeff'] for x in z])
    lookup = positions(bygrade(0,4)[0])
    jobs = [(j,r) for j in range(528) for r in range(128) if tags[j]==tags[r]]
    left = len(jobs)+1
    a = np.zeros((len(lookup),left+len(H)),dtype=np.uint16)
    for idx,(j,r) in enumerate(jobs):
        nz = np.flatnonzero(pivot[r])
        a[[lookup[cat(cols[j],cols[i])] for i in nz],idx] = pivot[r,nz]
    _,_,q = tracecoeff(t)
    for i,j in zip(*np.nonzero(q)):
        k = lookup[cat(cols[i],cols[j])]
        a[k,left-1] = (int(a[k,left-1])+q[i,j])%P
    for i,letter in enumerate(ACTIVE):
        for j,w in enumerate(cubic):
            k = lookup[cat((letter,),w)]
            a[k,left:] = (a[k,left:]+H[:,i,j])%P
    print(label,'system',a.shape,flush=True)
    with (folder/'quartic.in').open('wb+') as stream:
        np.array([len(a),left,len(H)],np.int32).tofile(stream)
        a.tofile(stream)
        stream.seek(0)
        result = subprocess.check_output([str(exe)],stdin=stream)
    sol = np.frombuffer(result,dtype=np.uint16).reshape(left,-1)
    for k in range(0,len(a),64):
        b = a[k:k+64]
        actual = (b[:,:left].astype(float) @ sol.astype(float)).astype(np.int64)%P
        require(np.array_equal(actual,b[:,left:]), 'quartic residual')
    path = folder/(label+'matrix.npz')
    np.savez_compressed(path,jobs=np.array(jobs),sol=sol)
    print(path,sol.shape,'nonzero rows',np.any(sol,axis=1).sum(),flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--test',type=int,choices=(0,1))
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        exe = Path(tmp)/'rows'
        libs = ['-framework','Accelerate'] if sys.platform=='darwin' else ['-lblas']
        subprocess.run([os.getenv('CXX','c++'),'-O3','-std=c++17',
                        str(Path(__file__).with_suffix('.cpp')),*libs,'-o',str(exe)],check=True)
        for t in ([0,1] if args.test is None else [args.test]):
            generate(args.directory,t,exe)

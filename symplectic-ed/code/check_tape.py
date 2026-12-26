"""Compare the exported dyadic certificate with Lean source, independently of the generator."""
import re, hashlib, sys
from base64 import b64decode
from pathlib import Path

def load():
    stream=[]
    for path in sorted(Path('lean/SP03').glob('BallData[0-9]*.lean'),key=lambda x:int(x.stem[8:])):
        for line in re.findall(r'^  "([^"]*)"[,\]]$',path.read_text(),flags=re.M):
            data=b64decode(line,validate=True)
            if not data or len(data)%84:
                raise ValueError("incomplete dyadic certificate word")
            for i in range(0,len(data),84):
                word=int.from_bytes(data[i:i+84],'big')
                if word.bit_length()>666:
                    raise ValueError("nonzero dyadic padding")
                stream.append(word)
    if not stream:
        raise ValueError("missing Lean table")
    return stream

def unpack(x):
    def pop(bits):
        nonlocal x
        x,v=divmod(x,1<<bits)
        return v
    t=pop(98)
    d,e,D=(1<<pop(8) for i in range(3))
    eta,z=pop(224),pop(160)
    b=x
    if 2*eta*D**2+2*z*d*D+32*b*d**2>=2*e*d**2*D or z*D+32*b*d>=e*d*D:
        raise ArithmeticError("bad scalar certificate")
    return [t,d,e,D,eta,z,b]

def check(sources):
    words=load()
    rows=[unpack(x) for x in words]
    end=0
    for t,d,e,D,*_ in rows:
        rad,rem=divmod(1<<80,D)
        if rem or end>=t-rad:
            raise ArithmeticError("overlap or bad denominator")
        end=t+rad
    print("scalar and interval records",len(rows),"digest",hashlib.sha256(
        ''.join(str(k)+'\n' for k in words).encode()).hexdigest())
    if sources:
        expected=sorted(list(map(int,line.split())) for p in sources for line in Path(p).read_text().splitlines())
        if rows!=expected:
            raise ValueError("recomputed table differs, check proposal arithmetic and BLAS versions")
        print("recomputed integer fields agree",len(rows))
if __name__=="__main__":
    check(sys.argv[1:])

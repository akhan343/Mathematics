"""Check the pinned source digest and extract the transitive Lean imports."""
from pathlib import Path
import hashlib, re, sys, tarfile
from collections import Counter
from urllib.request import urlopen
from tempfile import TemporaryDirectory

commit = 'fe18309ba63388af480aa1ebd3190139ce9bdd05'
digest = 'a8667abe9eb72ddd961cc8b030a85c0dda670a48e007279d71ea777d4fe9638f'
url = 'https://codeload.github.com/nuodeng33/open-math-lean-studies/tar.gz/' + commit
base = Path(__file__).resolve().parent
roots = ['SharpLimits.Main','KhanSieve.Main','Connections.SmallBudgets']
# Two changed lemma names/orientations in the workspace release candidate.
# Both edits affect proof tactics only. Check the original text before porting.
port = {
    'BudgetAsymptotics.Differential':
        (b'coeff_pderiv,_root_.zero_apply', b'coeff_pderiv,Finsupp.zero_apply'),
    'ReverseBounds.Packets':
        (b'simp [coeff_X,hj,show', b'simp [coeff_X,Ne.symm hj,show'),
}
def build(tar):
    if hashlib.sha256(tar.read_bytes()).hexdigest() != digest:
        raise ValueError("unexpected source digest")
    seen = {}
    with tarfile.open(tar, mode="r:gz") as f:
        lookup = {x.name.split('/Monograph/',1)[-1]:f.extractfile(x).read() for x in f if x.isfile() and '/Monograph/' in x.name and x.name.endswith('.lean')}
        def visit(name):
            if name in seen or name.split('.')[0] in ('Mathlib','Lean','Std','Init','Batteries','Aesop','Qq'): return
            if not re.fullmatch(r'\w+(?:\.\w+)*', name):
                raise ValueError(name)
            path = name.replace('.','/')+'.lean'
            inp = path if path in lookup else 'Legacy4371/'+path
            data = lookup[inp]
            if name in port:
                old, new = port[name]
                if data.count(old) != 1: raise ValueError(name)
                data = data.replace(old, new)
            seen[name] = data
            for x in re.findall(r'^\s*(?:public\s+)?import\s+(?:all\s+)?([\w.]+)', data.decode(), re.M):
                visit(x)
        for name in roots: visit(name)
    print(len(seen), Counter(x.split('.')[0] for x in seen))
    for name,data in seen.items():
        out = base / 'upstream' / (name.replace('.','/')+'.lean')
        out.parent.mkdir(exist_ok=True, parents=True)
        if not out.exists() or data != out.read_bytes(): out.write_bytes(data)

if __name__ == "__main__":
    if len(sys.argv)>1: build(Path(sys.argv[1]))
    else:
        with TemporaryDirectory() as tmp:
            src = Path(tmp)/'proof.tar.gz'
            with urlopen(url) as stream: src.write_bytes(stream.read())
            build(src)

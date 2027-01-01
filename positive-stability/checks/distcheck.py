"""Check the three source archives against the files actually reviewed."""
from pathlib import Path
from zipfile import ZipFile
from re import findall
archives=[('positive-stability-source.zip','positive-stability/'),('submission/hexagon-source.zip',''),('submission/supplement.zip','')]
for number,(path,base) in enumerate(archives):
    with ZipFile(path) as z:
        names=z.namelist()
        assert len(names)==len(set(names))
        for name in names:
            assert name.startswith(base)
            p=Path(name.removeprefix(base))
            assert not p.is_absolute() and '..' not in p.parts
            assert not any(x in p.parts for x in ('.lake','.git','__pycache__'))
            assert z.read(name)==p.read_bytes()
        if number==1:
            assert names==sorted(str(f) for f in Path('.').glob('*.tex'))
        else:
            for file in ['lean-toolchain','lakefile.toml','lake-manifest.json','Audit.lean','Direct.lean',
                         'verify.sh','logs/kernel.txt','logs/axioms.txt','reviews/semantic.md',
                         'checks/replay.py','checks/generate.py','checks/exact.py','checks/precision.py',
                         'checks/integrity.py','logs/twodelete.txt','scaling-4.txt','smallD.txt']:
                assert base+file in names
            assert all(base+str(f) in names for f in Path('lean').rglob('*.lean'))
            if number==0:
                for md in (Path('README.md'),Path('RESEARCH.md'),Path('submission/hexagon.md')):
                    for target in findall(r'\]\(([^)]+)\)',md.read_text()):
                        if '://' in target or target.endswith('/') or target.startswith('#'):continue
                        item=(md.parent/target).resolve().relative_to(Path.cwd())
                        assert base+str(item) in names,item
        print(path,len(names),'entries verified')

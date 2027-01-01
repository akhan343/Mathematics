"""Build distribution archives from a specific set of tracked paths or sources."""
from pathlib import Path
import hashlib, zipfile
root=Path(__file__).resolve().parents[1]
if root != Path.cwd():
    raise SystemExit('Run from project root')
def select(p):
    if p.is_symlink() or not p.is_file() or '__pycache__' in p.parts: return False
    if len(p.parts)==1:
        return p.suffix in ('.md','.toml','.tex','.pdf','.lean','.sh','.txt','.py','.json') or p.name in ('lean-toolchain','.gitignore')
    return p.parts[0] in ('checks','lean','discovery','logs','reviews','submission') and p.suffix in ('.lean','.md','.sh','.py','.cpp','.txt','.json')
files=sorted([p for d in ('checks','lean','discovery','logs','reviews','submission') for p in Path(d).rglob('*') if select(p)]+[p for p in Path('.').iterdir() if select(p)])
def archive(name,paths,folder=''):
    with zipfile.ZipFile(name,'w',zipfile.ZIP_DEFLATED) as out:
        for p in paths:out.write(p,folder+str(p))
    with zipfile.ZipFile(name) as f:
        if f.testzip() is not None:raise ValueError('corrupt zip')
    print(hashlib.sha256(Path(name).read_bytes()).hexdigest(),name)
archive('submission/hexagon-source.zip',sorted(Path('.').glob('*.tex')))
archive('submission/supplement.zip',[p for p in files if p.parts[0]!='submission' and p.suffix not in ('.pdf','.tex')])
archive('positive-stability-source.zip',files,'positive-stability/')

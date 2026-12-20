"""Make a self-contained source bundle with the workspace's locked Lean dependencies."""
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
from hashlib import sha256
import tomllib

here=Path(__file__).resolve().parents[1]
root=here.parent
out=here/'build'/'AC11.zip'
out.parent.mkdir(exist_ok=True)
config=(root/'lakefile.toml').read_text()
parsed=tomllib.loads(config)
assert parsed['lean_lib'][0]==dict(name='AC11',srcDir='sign-permanent/lean')
conf=config.split('[[lean_lib]]')[0].split('defaultTargets')[0]+'defaultTargets = ["AC11"]\n\n'
conf+='[[require]]'+config.split('[[require]]')[1].split('[[lean_lib]]')[0]
conf+='[[lean_lib]]'+config.split('[[lean_lib]]')[1].rstrip()+'\n'
assert tomllib.loads(conf)['require']==parsed['require']
files={'lakefile.toml':conf.encode(),'lean-toolchain':(root/'lean-toolchain').read_bytes(),
       'lake-manifest.json':(root/'lake-manifest.json').read_bytes(),
       '.gitignore':b'/.lake/\n.DS_Store\n',
       'README.md':b"""# AC-11 partial results

Open the [project overview and instructions](sign-permanent/README.md),
[manuscript](sign-permanent/permanent.pdf) or [verification report](sign-permanent/REPORT.md).
This export uses only the AC11 library as a default target. Run lake build,
then lake env lean sign-permanent/lean/AuditAC11.lean. The workspace build
and audit log files include unrelated projects from the parent repository.
The proof dependencies are pinned, and their sources are fetched by Lake.
"""}
for d in ['code','lean','logs','certificates']:
    for f in (here/d).rglob('*'):
        if f.is_file() and '__pycache__' not in f.parts and f.name!='.DS_Store':
            files[f.relative_to(root).as_posix()]=f.read_bytes()
for f in ['.gitignore','README.md','REPORT.md','RESEARCH.md','ISSUE.md','HEXAGON.md',
          'permanent.tex','permanent.pdf','reproduce.sh']:
    files['sign-permanent/'+f]=(here/f).read_bytes()
contents=''.join(sha256(b).hexdigest()+'  '+f+'\n' for f,b in sorted(files.items()))
files['SHA256SUMS']=contents.encode()
with ZipFile(out,'w') as z:
    for name,b in sorted(files.items()):
        info=ZipInfo('AC11/'+name,(2026,12,20,0,0,0))
        info.external_attr=(0o100755 if name.endswith('.sh') else 0o100644)<<16
        z.writestr(info,b,compress_type=ZIP_DEFLATED)
with ZipFile(out) as z:
    assert z.testzip() is None and len(z.namelist())==len(files)
    for name,b in files.items(): assert z.read('AC11/'+name)==b
print(len(files),'files',sha256(out.read_bytes()).hexdigest(),out)

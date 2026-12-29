"""Create a deterministic standalone source distribution from the Mathematics checkout."""
from pathlib import Path
import hashlib
import json
import sys
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

base=Path(__file__).resolve().parents[1]
host=base if (base/"lakefile.toml").exists() else base.parent
out=Path(sys.argv[1]) if len(sys.argv)>1 else base/"polynomial-evaluation-source.zip"
files={}
for pattern in ("*.md","*.tex","*.pdf","*.sh","lean/**/*.lean","code/*.py","code/*.cpp",
                "code/*.json","certificates/*.json","logs/*.txt","frontier/*.md","frontier/*.sh",
                "frontier/*.lean","frontier/*.tex","frontier/*.pdf","frontier/code/*.py",
                "frontier/code/*.cpp","frontier/certificates/*.json","frontier/logs/*.txt",
                "sharp/*.lean","sharp/Transfer/*.lean","sharp/*.tex","sharp/*.pdf","sharp/*.md",
                "sharp/*.sh","sharp/*.py","sharp/*.toml","sharp/*.json","sharp/lean-toolchain",
                "sharp/.gitignore","sharp/logs/*.txt","sharp/sieve/*.md","sharp/sieve/*.py",
                "sharp/sieve/*.txt"):
    for path in base.glob(pattern):
        files[path.relative_to(base).as_posix()]=path.read_bytes()
for name in ("lake-manifest.json","lean-toolchain"):
    files[name]=(host/name).read_bytes()
manifest=json.loads(files["lake-manifest.json"])
tau=next(q for q in manifest['packages'] if q['name']=='TauCeti')
files["lakefile.toml"]=f"""name = "{manifest['name']}"
version = "0.1.0"
defaultTargets = ["MF25"]

[[require]]
name = "TauCeti"
git = "{tau['url']}"
rev = "{tau['inputRev']}"

[[lean_lib]]
name = "MF25"
srcDir = "lean"
""".encode()
files[".gitignore"]=b".lake/\n*.aux\n*.out\n*.log\n*.toc\n__pycache__/\n*.zip\n"
files['SHA256SUMS']=''.join(hashlib.sha256(v).hexdigest()+'  '+k+'\n'
                            for k,v in sorted(files.items())).encode()
with ZipFile(out,"w",compression=ZIP_DEFLATED) as z:
    for k,v in sorted(files.items()):
        info=ZipInfo('polynomial-evaluation/'+k,date_time=(2026,12,26,0,0,0))
        info.create_system=3
        info.external_attr=(0o100755 if k.endswith('.sh') else 0o100644)<<16
        z.writestr(info,v,compress_type=ZIP_DEFLATED)
print(len(files),"files.",hashlib.sha256(out.read_bytes()).hexdigest(),out.name)

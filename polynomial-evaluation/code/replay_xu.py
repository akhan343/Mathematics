"""Optional independent local build of Minrui Xu's MF-25 results.

Run at the workspace root with the extracted pinned archive and a fresh directory.
The JSON contains input SHA-256 hashes and zero-based half-open line replacements.
No external olean is downloaded. Dependencies come from the host Lake project.
"""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

PIN = "f9a29f6b804ae5a03f105dfb6c8f448d879fd647"
HERE = Path(__file__).resolve().parent
src = Path(sys.argv[1]).resolve() / "MatrixFormal" / "MatrixCertificates"
work = Path(sys.argv[2]).resolve()
work.mkdir(parents=True,exist_ok=True)
if any(work.iterdir()):
    sys.exit("Supply an empty work directory to ensure a clean rebuild.")
env = dict(os.environ)
env['LEAN_PATH'] = str(work) + os.pathsep + subprocess.check_output(
    ["lake","env","printenv","LEAN_PATH"],text=True).strip()
lean = Path(subprocess.check_output(["lean","--print-prefix"],text=True).strip())/"bin"/"lean"
print("Xu revision",PIN,flush=True)
manifest=json.loads((HERE/"xu-port.json").read_text())
deps={}
for rel,(digest,edits) in manifest.items():
    orig=(src/rel).read_bytes()
    if hashlib.sha256(orig).hexdigest()!=digest:
        sys.exit("Unexpected source version in "+rel)
    lines=orig.decode().splitlines(keepends=True)
    for a,b,s in reversed(edits):
        lines[a:b]=[s]
    code=''.join(lines)
    dst=work/"MatrixCertificates"/rel
    dst.parent.mkdir(parents=True,exist_ok=True)
    dst.write_text(code)
    depnames=re.findall(r'^import MatrixCertificates\.([\w.]+)',code,re.M)
    deps[rel]={n.replace('.','/')+'.lean' for n in depnames}

def check(rel):
    source=Path('MatrixCertificates')/rel
    out=source.with_suffix('.olean')
    res=subprocess.run([lean,'-s65536','-o',out,source],cwd=work,env=env,
                       text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (work/source.with_suffix('.txt')).write_text(res.stdout)
    if res.returncode or 'sorryAx' in res.stdout or 'declaration uses `sorry`' in res.stdout:
        raise RuntimeError(rel+' failed\n'+res.stdout[-2500:])
    return rel

done=set()
with ThreadPoolExecutor(max_workers=2) as pool:
    while batch := sorted(m for m in deps if m not in done and deps[m] <= done):
        for name in pool.map(check,batch):
            print("checked",name,flush=True)
            done.add(name)
if done!=set(manifest):
    sys.exit("Missing dependencies")
print("Xu modules compiled",len(done),flush=True)
subprocess.run([lean,HERE.parent/"lean"/"Bridge.lean"],env=env,check=True)

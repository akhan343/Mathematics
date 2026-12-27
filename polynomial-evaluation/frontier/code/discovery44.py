"""Reproduce the degree 44 certificate via two deterministic searches."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json,subprocess,sys
from polyverify import rows,verify,refine
seek=Path(__file__).resolve().with_name("polyseek.py")
def search(*args):
    with TemporaryDirectory() as cwd:
        subprocess.run([sys.executable,str(seek),*map(str,args)],cwd=cwd,check=True)
        results={}
        for f in Path(cwd).glob('poly-*.json'):
            raw=json.loads(f.read_text())
            results[raw["k"],raw["s"]]=raw
        return results
def main():
    cases=[(k,s) for k in rows+[43] for s in ([1,-1] if not k%2 else [1])]
    raw=search(21216,200)
    for key,val in search(161123,1500,8,12,42,43).items():
        raw.setdefault(key,val)
    records=[]
    for key in cases:
        cert=refine(**raw[key])
        verify(**cert)
        records.append(cert)
    Path("axes44-replay.json").write_text(json.dumps(records,indent=1)+"\n")
    print("Recreated",len(records),"regularity certificates.")
if __name__=="__main__":main()

"""Fetch the public Colbrook dataset into a new directory and compare trusted digests."""
from pathlib import Path
from hashlib import sha256
from urllib.request import urlopen
import sys

base='https://raw.githubusercontent.com/ajt60gaibb/OpenProblemsInNLA/87bbfdef36b61e861e09e0b193b2d49cac9352ea/references/colbrook-arithmetic-2026-09-11/submitted/NLA_partial_results_submission_package/data/ac11/'
expected=Path(__file__).resolve().parents[1]/'certificates'/'colbrook'/'SHA256SUMS'
dest=Path(sys.argv[1])
dest.mkdir(parents=True,exist_ok=False)
for row in expected.read_text().splitlines():
    digest,name=row.split()
    if Path(name).name!=name: raise ValueError(name)
    data=urlopen(base+name,timeout=45).read()
    if sha256(data).hexdigest()!=digest: raise ValueError(name)
    (dest/name).write_bytes(data)
    print(name,'OK')

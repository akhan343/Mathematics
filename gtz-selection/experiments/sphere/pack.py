"""Bundle an unpacked set after replay against the supplied manifest."""
from pathlib import Path
import argparse
import runpy
import shutil
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

m = runpy.run_path(str(Path(__file__).with_name("replay.py")))
p = argparse.ArgumentParser(description=__doc__)
p.add_argument("directory", type=Path)
p.add_argument("output", type=Path)
args = p.parse_args()
with ZipFile(args.output, "x") as out:
    rows = m["MANIFEST"].read_text().splitlines()[1:]
    for t, rec in zip(m["indices"](), rows, strict=True):
        path = args.directory / m["name"](t)
        if rec.split()[-1] != m["digest"](path):
            raise ValueError(t)
        entry = ZipInfo(path.name, (2026, 12, 26, 0, 0, 0))
        entry.compress_type = ZIP_DEFLATED
        with path.open("rb") as part, out.open(entry, "w") as dest:
            shutil.copyfileobj(part, dest)
print(args.output, m["digest"](args.output))

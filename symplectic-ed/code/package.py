"""Assemble a standalone SP-03 source archive from the Mathematics workspace."""

import hashlib
import sys
import tomllib
import zipfile
from pathlib import Path

project = Path(__file__).resolve().parents[1]
root = project.parent
target = project / "build" / ("SP03-symmetric.zip" if "--symmetric" in sys.argv else "SP03.zip")
target.parent.mkdir(exist_ok=True)
include_data = "--with-data" in sys.argv
config = tomllib.loads((root / "lakefile.toml").read_text())
assert [item["name"] for item in config["require"]] == ["TauCeti"]
assert {"name": "SP03", "srcDir": "symplectic-ed/lean"} in config["lean_lib"]
files = {
    name: (root / name).read_bytes()
    for name in [
        "lean-toolchain",
        "lake-manifest.json",
        ".github/workflows/sp03.yml",
        ".gitignore",
    ]
}
files["Audit.lean"] = (project / "lean/Dependencies.lean").read_bytes()
files["README.md"] = b"""# SP-03 standalone edition

See [the formal result](symplectic-ed/lean/SP03/SymExact.lean) and the
[paper](symplectic-ed/symplectic.pdf). Sections 24 through 28 give
the diagonal lower bound and the symmetric upper bound.
The [LaTeX source](symplectic-ed/symplectic.tex) is self-contained.
The first four degrees are 4, 24, 544 and 31,392. At rank four the
proposed formula gives 65,664. This resolves the displayed conjecture
by counterexample. A simple general formula remains open.

The [lower bound](symplectic-ed/lean/SP03/JetCount.lean) uses a single
deformation with 30,976 regular points and 416 poles.
The [marked rank certificate](symplectic-ed/SYM_RANK.md) and
[projective tests](symplectic-ed/SYM_POWER.md) prove the upper bound
using a symmetric family. The exact count implies equation (14.6).
The proof does not assume that the full diagonal fiber is finite.

The Lake file selects SP03. The axiom audit covers SP03 and all imported
Tau Ceti and MathlibExt modules. The Lean sources include the coefficient
tables. See the [project overview](symplectic-ed/README.md) for replay
logs and optional regeneration commands. A single build thread limits
memory use during the large certificate checks.

Run `LEAN_NUM_THREADS=1 lake build` and `lake env lean Audit.lean` from this directory.
The optional data cache is excluded from Git and can be recovered by digest.
"""
dep = config["require"][0]
files["lakefile.toml"] = (
    f'''name = "{config["name"]}"
version = "{config["version"]}"
defaultTargets = ["SP03"]

[[require]]
name = "TauCeti"
git = "{dep["git"]}"
rev = "{dep["rev"]}"

[[lean_lib]]
name = "SP03"
srcDir = "symplectic-ed/lean"

[[lean_lib]]
name = "MathlibExt"
srcDir = "symplectic-ed/lean/vendor/atlas"
globs = ["MathlibExt.+"]
'''
).encode()
for f in project.rglob("*"):
    if not f.is_file():
        continue
    path = f.relative_to(project)
    if path.parts[0] not in {
        "code",
        "lean",
        "logs",
        "certificates",
    } and path.name not in {
        ".gitignore",
        "README.md",
        "CASES.md",
        "CONE.md",
        "AFFINE_CEIL.md",
        "PROJECTIVE_CEIL.md",
        "ESCAPE_CEIL.md",
        "SYM_TRACE.md",
        "SYM_BOUNDARY.md",
        "SYM_CANONICAL.md",
        "SYM_ADAPT.md",
        "SYM_SPECTRUM.md",
        "SYM_AFFINE.md",
        "SYM_AFFINE_HIGH.md",
        "SYM_AFFINE_NEXT.md",
        "SYM_FOURTH.md",
        "SYM_POWER.md",
        "SYM_FOUR.md",
        "SYM_THREE.md",
        "SYM_SYZ.md",
        "SYM_RANK.md",
        "SYM_PLACE.md",
        "SYM_HIDDEN.md",
        "SYM_COMPRESS.md",
        "REPORT.md",
        "RESEARCH.md",
        "symplectic.pdf",
        "symplectic.tex",
        "check.sh",
        "requirements.txt",
    }:
        continue
    if any(p in path.parts for p in ("__pycache__", ".venv", "build", ".DS_Store")):
        continue
    files[str(f.relative_to(root))] = f.read_bytes()
if include_data:
    for line in (project / "certificates" / "SHA256SUMS").read_text().splitlines():
        digest, filename = line.split()
        if filename in {"extra.npz","expanded.npz","returned.npz"}:
            continue
        path = project / "build" / "data" / filename
        raw = path.read_bytes()
        assert hashlib.sha256(raw).hexdigest() == digest
        files[str(path.relative_to(root))] = raw
with zipfile.ZipFile(target, "w") as archive:
    for name, data in sorted(files.items()):
        info = zipfile.ZipInfo("SP03/" + name, (2026, 12, 18, 0, 0, 0))
        info.external_attr = 0o100644 << 16
        archive.writestr(info, data, compress_type=zipfile.ZIP_DEFLATED)
with zipfile.ZipFile(target) as archive:
    assert archive.testzip() is None
print(
    "archive",
    target.name,
    "entries",
    len(files),
    "bytes",
    target.stat().st_size,
    "sha256",
    hashlib.sha256(target.read_bytes()).hexdigest(),
)

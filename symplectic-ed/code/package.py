"""Assemble a standalone SP-03 source archive from the Mathematics workspace."""

import hashlib
import sys
import tomllib
import zipfile
from pathlib import Path

project = Path(__file__).resolve().parents[1]
root = project.parent
target = project / "build" / "SP03.zip"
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

See the [project overview and reproduction commands](symplectic-ed/README.md)
and [proposed solution](symplectic-ed/symplectic.pdf). The root Lake file selects
only SP03 as a default target. The audit covers SP03 and all imported Tau Ceti
and MathlibExt modules. Workspace totals refer to the parent repository.
Equation (14.6) remains open in Lean. The [statement inspection](symplectic-ed/logs/equation14.txt)
records the hypotheses of the reductions. Section 20 proves
that the independent diagonal has a pole and any finite diagonal quotient
requires positive correction. See the [corrected test](symplectic-ed/lean/SP03/DiagPoleLoss.lean).
Section 21 combines 30,976 regular points with 416 poles. The [sixteen cases](symplectic-ed/CASES.md)
are resolved in the written proof of case thirteen in Section 22.
The [orbit proofs](symplectic-ed/lean/SP03/FlowConclusion.lean) and
[simultaneous pole count](symplectic-ed/lean/SP03/JetCount.lean) prove
D4 >= 31,392 and q3 >= 14,608. The case equations force index 13.
[Theorem 24.1 and Corollary 24.3](symplectic-ed/lean/SP03/JetEquation.lean)
leave the upper bound D4 <= 31,393 to prove the generic count and (14.6).
Finiteness of the diagonal fiber would also give the full case-thirteen
conclusion under that bound. The [projective condition](symplectic-ed/CONE.md)
is an alternative to assuming finiteness. Its use in the transfer theorem
is formalized, while the graded calculation remains external.

Run `LEAN_NUM_THREADS=3 lake build` and `lake env lean Audit.lean` from this directory.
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

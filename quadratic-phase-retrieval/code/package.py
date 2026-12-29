"""Create deterministic ZIP containers for the standalone project and TeX upload.

Run after check.sh. No code or logs go into the Hexagon source bundle.
"""
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo
from hashlib import sha256

ROOT = Path(__file__).resolve().parents[1]


def files(name, endings):
    return {p.relative_to(ROOT).as_posix() for p in (ROOT / name).rglob("*")
            if p.is_file() and not p.is_symlink() and p.suffix in endings
            and "__pycache__" not in p.parts}


def pack(dest, sources):
    with ZipFile(ROOT / dest, "w", compression=ZIP_DEFLATED, compresslevel=9) as out:
        for source in sorted(sources):
            p = ROOT / source
            if not p.is_file() or p.is_symlink():
                raise ValueError(source)
            info = ZipInfo(source, (2026, 12, 27, 0, 0, 0))
            info.create_system = 3
            info.external_attr = (0o100755 if source.endswith(".sh") else 0o100644) << 16
            out.writestr(info, p.read_bytes(), compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(ROOT / dest) as check:
        if check.testzip() is not None or set(check.namelist()) != sources:
            raise ValueError("incomplete ZIP")
        for name in sources:
            if check.read(name) != (ROOT / name).read_bytes():
                raise ValueError(name)
    print(dest, len(sources), "files", sha256((ROOT / dest).read_bytes()).hexdigest())


if __name__ == "__main__":
    tex = {"phase-retrieval.tex", "references.tex", "certificates/table.tex"} | files("sections", {".tex"})
    full = (tex | {"phase-retrieval.pdf", "lakefile.toml", "lake-manifest.json", "lean-toolchain",
                  "Audit.lean", "check.sh", "discover.sh", "README.md", "REPORT.md",
                  "RESEARCH.md", "HEXAGON.md", "requirements.txt", ".gitignore"}
            | files("lean", {".lean"}) | files("code", {".py"})
            | files("certificates", {".json"}) | files("notes", {".md"})
            | files("logs", {".txt", ".log", ".json"}))
    pack("hexagon-source.zip", tex)
    pack("quadratic-phase-retrieval-source.zip", full)

"""Make deterministic ZIPs of a reviewed project, excluding caches and drafts."""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

root = Path(__file__).resolve().parents[1]
release = "sparse-outlier-deflation"
ancillary = root / "submission"
tex = sorted(root.glob("*.tex"))
dirs = ["lean", "docs", "scripts", "logs", "third_party", "submission",
        "chain_checks", "cubic_checks", "experiments", "filtered_checks", "packed_checks"]


def inputs():
    for name in (".gitignore", "README.md", "REPORT.md", "lake-manifest.json",
                 "lakefile.toml", "lean-toolchain", "deflation.pdf"):
        yield root / name
    yield from tex
    yield from root.glob("*.lean")
    for name in dirs:
        for p in (root / name).rglob("*"):
            if any(t in (".lake", ".git", "__pycache__", ".DS_Store", "checkpoint")
                   for t in p.relative_to(root).parts):
                continue
            if p.is_file() and not p.is_symlink() and p.suffix not in (".zip", ".pyc"):
                yield p


def archive(dest, files, prefix="", hashes=True):
    payload = {p.relative_to(root).as_posix(): p.read_bytes() for p in sorted(files)}
    if hashes:
        payload["SHA256SUMS"] = "".join(
            f"{sha256(data).hexdigest()}  {name}\n" for name, data in payload.items()
        ).encode()
    with ZipFile(dest, "w") as z:
        for name, data in payload.items():
            info = ZipInfo(prefix + name, (2026, 12, 30, 0, 0, 0))
            info.create_system = 3
            info.external_attr = (0o100755 if name.endswith(".sh") else 0o100644) << 16
            z.writestr(info, data, compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(dest) as z:
        assert z.testzip() is None
        assert all(z.read(prefix + name) == data for name, data in payload.items())
    print(sha256(dest.read_bytes()).hexdigest(), dest.name, len(payload), "files")


if __name__ == "__main__":
    files = list(inputs())
    archive(ancillary / "hexagon-source.zip", tex, hashes=False)
    archive(ancillary / "lean-supplement.zip", [
        p for p in files if p.relative_to(root).parts[0] in
        {"lean", "third_party", "logs", "docs", "REPORT.md", "README.md",
         "lake-manifest.json", "lakefile.toml", "lean-toolchain"}
        or p.suffix == ".lean" or p.name in {"verify.sh", "dependencies.py"}
    ])
    archive(root / (release + "-source.zip"), files, release + "/")

"""Assemble a standalone source tree and a minimal article ZIP.

Run from anywhere using Python 3.10 or newer. No Lake or TeX caches are copied.
The SHA-256 manifest covers the files in the project source ZIP.
"""
from hashlib import sha256
from pathlib import Path
import re
import zipfile

ROOT = Path(__file__).resolve().parents[1]
TOP = ("Audit.lean", "Walk.lean", "Statements.lean", "lean-toolchain",
       "lake-manifest.json", "lakefile.toml", "README.md", "REPORT.md",
       "RESOLUTION.md", "HEXAGON.md", "recovery.tex", "recovery.pdf", ".gitignore")
EXT = {".lean", ".py", ".cpp", ".sh", ".md", ".tex", ".json", ".csv", ".tsv", ".log"}


def files():
    for name in TOP:
        yield Path(name)
    for folder in ("code", "lean", "research", "logs"):
        for p in sorted((ROOT / folder).rglob("*")):
            if p.is_file() and not p.is_symlink() and p.suffix in EXT:
                yield p.relative_to(ROOT)


def blob(p):
    data = (ROOT / p).read_bytes()
    if p.name in {"lean4lean.log", "clean-build.log"}:
        # Redact user-specific local paths. Keep diagnostics and tool versions.
        data = re.sub(rb"'/[^\n']*/\.lake/build/", b"'./.lake/build/", data)
        data = re.sub(rb"Fresh project in /[^\n]+", b"Fresh project in <temporary directory>", data)
    return data


def bundle(outfile, data):
    dest = ROOT / outfile
    with zipfile.ZipFile(dest, "w") as z:
        for name in sorted(data):
            info = zipfile.ZipInfo(name, (2026, 12, 29, 0, 0, 0))
            info.create_system = 3
            info.external_attr = (0o100755 if name.endswith(".sh") else 0o100644) << 16
            z.writestr(info, data[name], compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    with zipfile.ZipFile(dest) as z:
        if z.testzip() is not None or set(z.namelist()) != set(data):
            raise ValueError("ZIP member or checksum failure")
        for name, content in data.items():
            if z.read(name) != content:
                raise ValueError(name)
    print(outfile, len(data), "files,", dest.stat().st_size, "bytes")
    return sha256(dest.read_bytes()).hexdigest() + "  " + outfile + "\n"


def main():
    project = {p.as_posix(): blob(p) for p in files()}
    if b"Clean build and dependency checks passed." not in project["logs/clean-build.log"]:
        raise RuntimeError("Missing successful clean build")
    if b"All deterministic replays passed." not in project["logs/test.log"]:
        raise RuntimeError("Missing test result")
    article = {}
    todo = ["recovery.tex"]
    while todo:
        name = todo.pop()
        if name not in article:
            article[name] = project[name]
            todo.extend(re.findall(r"\\input\{([^}]+)\}", project[name].decode("utf8")))
    project["CHECKSUMS.sha256"] = "".join(
        f"{sha256(content).hexdigest()}  {name}\n"
        for name, content in sorted(project.items())).encode()
    report = bundle("hexagon-source.zip", article)
    report += bundle("low-rank-recovery-source.zip", {"low-rank-recovery/" + k: v for k, v in project.items()})
    (ROOT / "SHA256SUMS").write_text(report)
    print(report, end="")


if __name__ == "__main__":
    main()

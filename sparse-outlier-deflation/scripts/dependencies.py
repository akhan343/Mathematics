"""Check the resolved dependency graph and inventory all local Lean imports."""
import hashlib
import json
from pathlib import Path
import re
import subprocess

base = Path(__file__).resolve().parents[1]


def run(cwd, *command):
    return subprocess.check_output(command, cwd=cwd, text=True).strip()


def require(ok, message):
    if not ok:
        raise SystemExit(message)


toolchain = (base / "lean-toolchain").read_text().strip()
version = run(base, "lean", "--version")
print(toolchain)
print(version)
print(run(base, "lake", "--version"))
require(toolchain.split(":v")[-1] in version, "wrong Lean toolchain")
manifest = json.loads((base / "lake-manifest.json").read_text())
for pkg in manifest["packages"]:
    path = base / manifest["packagesDir"] / pkg["name"]
    revision = run(path, "git", "rev-parse", "HEAD")
    require(re.fullmatch("[0-9a-f]{40}", revision) and revision == pkg["rev"],
            "unexpected revision of " + pkg["name"])
    require(not run(path, "git", "status", "--porcelain", "--untracked-files=no"),
            "tracked dependency changes in " + pkg["name"])
    print(pkg["name"], revision, pkg["url"])

src = base / "lean"
modules = {".".join(p.relative_to(src).with_suffix("").parts): p
           for p in src.rglob("*.lean")}
visited = set()
todo = ["KE01"]
while todo:
    mod = todo.pop()
    if mod in visited:
        continue
    visited.add(mod)
    data = modules[mod].read_text()
    todo.extend(re.findall(r"^(?:public )?import (KE01\.\w+)", data, re.M))
    require(not re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe)\b", data),
            "review forbidden token in " + mod)
require(visited == set(modules), "local modules unreachable from KE01 " +
        str(set(modules) - visited))
print(len(visited), "local modules reachable from KE01")
for mod in sorted(visited):
    print(hashlib.sha256(modules[mod].read_bytes()).hexdigest(), mod)


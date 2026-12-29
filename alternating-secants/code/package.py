"""Create a deterministic TeX deposit and standalone project archive.

Run from the project folder after the verification logs are complete.
Draft bundles are useful for checking typesetting and manifest generation.
"""
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
import argparse
import hashlib
import re
import stat


def export(path, sources, prefix):
    total = 0
    with ZipFile(path, 'w', compression=ZIP_DEFLATED, compresslevel=6) as out:
        for source in sorted(sources):
            if source.is_symlink() or not source.is_file():
                raise ValueError(source)
            name = prefix + source.as_posix()
            item = ZipInfo(name, (2026, 12, 29, 0, 0, 0))
            item.create_system = 3
            item.compress_type = ZIP_DEFLATED
            item.external_attr = ((stat.S_IFREG | (0o755 if source.suffix == '.sh' else 0o644)) << 16)
            content = source.read_bytes()
            total += len(content)
            if len(content) >= 100 * 2**20:
                raise ValueError(f'large object {source}')
            out.writestr(item, content)
    with ZipFile(path) as check:
        bad = check.testzip()
        if bad:
            raise ValueError(bad)
    print(path, len(sources), 'files, bytes raw', total, 'compressed', path.stat().st_size)
    return total


def tex_sources():
    todo = [Path('secants.tex')]
    seen = set()
    while todo:
        path = todo.pop()
        if path in seen:
            continue
        seen.add(path)
        for s in re.findall(r'\\input\{([^}]+)\}', path.read_text()):
            src = Path(s)
            if src.is_absolute() or len(src.parts) != 1:
                raise ValueError(s)
            todo.append(src.with_suffix('.tex'))
    return seen


def inventory():
    out = set(tex_sources())
    for pattern in ('*.md', '*.lean', '*.sh', 'lake*', 'lean-toolchain', 'secants.pdf',
                    '.gitignore'):
        out.update(p for p in Path('.').glob(pattern) if p.is_file())
    for folder in ('code', 'certificates', 'logs', 'lean', 'notes', 'third_party'):
        for p in Path(folder).rglob('*'):
            if not p.is_file() or '__pycache__' in p.parts or p.name == '.DS_Store':
                continue
            if p.suffix in {'.pyc', '.olean', '.o'}:
                continue
            out.add(p)
    return out


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument('--tex-only', action='store_true')
    a.add_argument('--verify', action='store_true')
    args = a.parse_args()
    manifest = Path('SHA256SUMS')
    if args.verify:
        files = {}
        for line in manifest.read_text().splitlines():
            h, name = line.split('  ', 1)
            p = Path(name)
            if p.is_absolute() or '..' in p.parts or p in files or digest(p) != h:
                raise ValueError(f'invalid manifest entry {name}')
            files[p] = h
        expected = inventory()
        if set(files) != expected:
            raise ValueError(f'manifest inventory mismatch {sorted(set(files) ^ expected)[:10]}')
        print('Verified', len(files), 'file digests')
        return
    tex = Path('hexagon-tex.zip')
    n = export(tex, tex_sources(), '')
    if tex.stat().st_size > 100 * 2**20 or n + tex.stat().st_size > 250 * 2**20:
        raise ValueError('TeX bundle too large')
    if args.tex_only:
        return
    files = inventory()
    manifest.write_text(''.join(f'{digest(p)}  {p.as_posix()}\n' for p in sorted(files)))
    archive = Path('tr31-source.zip')
    export(archive, files | {manifest}, 'alternating-secants/')
    for p in (tex, manifest, archive):
        print(digest(p), p)


if __name__ == '__main__':
    main()

"""Create a source distribution and a separate pdfLaTeX upload tree."""
from pathlib import Path
from zipfile import ZipFile, ZIP_DEFLATED, ZipInfo
import hashlib
import re
import sys

root = Path(__file__).resolve().parents[1]
target = root / 'dist'
target.mkdir(exist_ok=True)
tex = set()

def include_tex(p):
    if p in tex:
        return
    tex.add(p)
    for x in re.findall(r'\\input\{([^}]+)\}', p.read_text()):
        include_tex(root / (x if x.endswith('.tex') else x + '.tex'))

def archive(name, paths, prefix=''):
    path = target / name
    with ZipFile(path, 'w') as z:
        for p in sorted(paths):
            assert p.is_file() and not p.is_symlink() and p.is_relative_to(root)
            zi = ZipInfo(prefix + p.relative_to(root).as_posix(), (2026,12,29,0,0,0))
            zi.external_attr = 0o100644 << 16
            z.writestr(zi, p.read_bytes(), compress_type=ZIP_DEFLATED, compresslevel=9)
    with ZipFile(path) as z:
        assert z.testzip() is None
        print(name, len(z.namelist()), 'files', path.stat().st_size, 'bytes')
    return hashlib.sha256(path.read_bytes()).hexdigest() + '  ' + name

include_tex(root/'tails.tex')
hashes = [archive('tensor-condition-tails-pdfLaTeX.zip', tex)]
if '--tex-only' not in sys.argv:
    for required in ['logs/build.log','logs/axioms.log','README.md','tails.pdf']:
        assert (root / required).stat().st_size > 0, required
    files = tex | set(root.glob('*.md')) | {root/name for name in (
        '.gitignore','lakefile.toml','lake-manifest.json','lean-toolchain','Audit.lean','Inventory.lean','Dependencies.lean','tails.pdf')}
    for folder in ('computation','geometry','lean','library-search','literature','logs','tools'):
        for p in (root / folder).rglob('*'):
            if (not p.is_file() or p.suffix in ['.tex','.pyc'] or
                    any(x.startswith('.') or x == '__pycache__' for x in p.relative_to(root).parts)):
                continue
            files.add(p)
    hashes.append(archive('tensor-condition-tails-source.zip', files, 'tensor-condition-tails/'))
    (target / 'SHA256SUMS').write_text('\n'.join(hashes)+'\n')

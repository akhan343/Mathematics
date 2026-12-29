#!/usr/bin/env python3
"""Create repeatable local distribution archives and verify their contents."""
import hashlib
import os
from pathlib import Path
import re
import zipfile

ROOT = Path(__file__).resolve().parent
OUT = ROOT/'release'
EXCLUDE = {'.lake','.git','.github-local','__pycache__','release','SHA256SUMS','.DS_Store','.venv'}
PAPER = 'weighted-products'
ARCHIVE = 'weighted-frame-products'
FIXED = (2026,12,29,0,0,0)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def audit_logs():
    from regression import check_sources
    check_sources()
    build=(ROOT/'logs'/'build.txt').read_text()
    summary=(ROOT/'logs'/'axioms.txt').read_text()
    replay=(ROOT/'logs'/'kernel.txt').read_text()
    expected={'FR09'} | {'FR09.'+f.stem for f in (ROOT/'FR09').glob('*.lean')}
    got=set(re.findall(r'^Module (\S+), \d+ declarations$',summary,re.M))
    if got != expected or 'error:' in summary or 'error:' in build:
        raise RuntimeError('build/axiom logs do not cover current modules')
    if 'Build exit 0' not in build or 'Checked 8567 declarations in 99 project modules.' not in summary:
        raise RuntimeError('check the final build and audit')
    for checker in ('leanchecker','leanchecker-paranoid'):
        body=replay.split(f'lake env {checker} --verbose FR09\n')
        if len(body)!=2 or f'{checker} exit 0' not in body[1]:
            raise RuntimeError('missing checker log for '+checker)
        items=re.findall(r'^replaying (\S+)$',body[1].split(f'{checker} exit 0')[0],re.M)
        if set(items)!=expected or len(items)!=len(expected):
            raise RuntimeError('incomplete checker coverage for '+checker)
    tests=(ROOT/'Audit.lean').read_text()
    names=re.findall(r'^#print axioms (\S+)$',tests,re.M)
    if len(set(names))!=len(names):
        raise RuntimeError('repeated theorem in audit')
    reports=re.findall(r"^'(\S+)' (?:depends on axioms|does not depend on any axioms)",summary,re.M)
    if set(names)!=set(reports):
        raise RuntimeError('missing axiom reports')
    if '2612 rectangular Jacobian certificates verified' not in (ROOT/'logs/full-replay.txt').read_text():
        raise RuntimeError('missing full replay')
    if '533 reduced certificates passed' not in (ROOT/'logs/extension.txt').read_text():
        raise RuntimeError('missing extension')
    print(f'{len(expected)} modules in both replays and {len(names)} theorem reports')


def inputs():
    for directory,subdirs,files in os.walk(ROOT):
        subdirs[:]=sorted(p for p in subdirs if p not in EXCLUDE)
        for name in sorted(files):
            if name in EXCLUDE or name.endswith(('.pyc','.DS_Store','~')):
                continue
            path=Path(directory)/name
            rel=path.relative_to(ROOT)
            if path.is_symlink():
                raise RuntimeError('unresolved link '+str(rel))
            if len(rel.parts)==1 and name.endswith(('.aux','.fdb_latexmk','.fls','.log','.out','.synctex.gz')):
                continue
            yield rel.as_posix(),path


def add(z,name,data):
    info=zipfile.ZipInfo(name,FIXED)
    info.create_system=3
    info.external_attr=0o100644<<16
    z.writestr(info,data,compress_type=zipfile.ZIP_DEFLATED,compresslevel=6)


def create(target,deposit):
    prefix='' if deposit else ARCHIVE+'/'
    expected={}
    with zipfile.ZipFile(target,'w') as z:
        for rel,path in sorted(inputs()):
            if deposit and (rel==PAPER+'.pdf' or rel.startswith('computation/previous/conference_certificate_')):
                continue
            data=path.read_bytes()
            expected[rel]=sha(data)
            add(z,prefix+rel,data)
        manifest=''.join(f'{v}  {k}\n' for k,v in expected.items())
        add(z,prefix+'SHA256SUMS',manifest.encode())
    with zipfile.ZipFile(target) as z:
        if z.testzip() is not None or len(z.infolist())!=len(expected)+1:
            raise RuntimeError('ZIP integrity check failed')
        for rel,digest in expected.items():
            if sha(z.read(prefix+rel))!=digest:
                raise RuntimeError('payload mismatch in '+rel)
        size=sum(i.file_size for i in z.infolist())
        if deposit:
            if target.stat().st_size>=100*2**20 or size+target.stat().st_size>=250*2**20:
                raise RuntimeError('review upload limits')
            if [n for n in z.namelist() if n.endswith('.tex')]!=[PAPER+'.tex']:
                raise RuntimeError('main TeX source ambiguous')
        print(target.name,len(z.namelist()),'files',target.stat().st_size,'bytes compressed,',size,'bytes unpacked')


if __name__=='__main__':
    audit_logs()
    OUT.mkdir(exist_ok=True)
    paths=[OUT/(ARCHIVE+'.zip'),OUT/(PAPER+'-hexagon.zip')]
    for path,deposit in zip(paths,[False,True],strict=True):
        create(path,deposit)
    (OUT/'SHA256SUMS').write_text(''.join(f'{sha(p.read_bytes())}  {p.name}\n' for p in paths))


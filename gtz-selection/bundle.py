"""Build a self-contained source archive, excluding dependency caches."""
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
from hashlib import sha256
import tomllib

here=Path(__file__).resolve().parent
root=here.parent

def collect():
    files={}
    for file in ('lean-toolchain','lake-manifest.json'):
        files[file]=(root/file).read_bytes()
    raw=(root/'lakefile.toml').read_text()
    conf=tomllib.loads(raw)
    if not any(v['name']=='RA18' and v['srcDir']=='gtz-selection/lean' for v in conf['lean_lib']):
        raise ValueError('unexpected project layout')
    pre=raw.split('[[lean_lib]]')[0]
    lake='\n'.join('defaultTargets = ["RA18"]' if line.startswith('defaultTargets') else line
                   for line in pre.splitlines())
    lake+='\n[[lean_lib]]\nname = "RA18"\nsrcDir = "gtz-selection/lean"\n'
    files['lakefile.toml']=lake.encode()
    files['.gitignore']=b'/.lake/\n.DS_Store\n'
    files['README.md']=b'# RA-18 in Lean 4\n\nPartial results on the real conjecture. See [project instructions](gtz-selection/README.md), [finite reduction](gtz-selection/decision.pdf), [full paper](gtz-selection/gtz.pdf) and [audit](gtz-selection/REPORT.md).\n\nRun `lake build` and `sh gtz-selection/check.sh` here. The archive excludes dependency caches.\n'
    for glob in ['*.md','*.tex','gtz.pdf','decision.pdf','.gitignore','bundle.py','requirements.txt','check.sh',
                 'lean/**/*.lean','experiments/**/*.py','experiments/**/*.cpp','experiments/**/*.txt',
                 'certificates/**/*.json','certificates/**/*.txt','logs/*.txt','logs/binary64.json']:
        for p in here.glob(glob):
            if p.name in {'workspace.txt','workspace-audit.txt'}:
                continue  # These contain results from other workspace projects.
            if p.is_file() and not p.is_symlink():
                files[str(p.relative_to(root))]=p.read_bytes()
    for name in ('gtz.pdf','decision.pdf','gtz.tex','decision.tex','completion.tex','surplus.tex','flat_all.tex','rational_flat.tex',
                 'pair_threshold.tex','paired_rank.tex','pair_strict.tex','symmetric_blocks.tex','inertia.tex','two_families.tex','experiments/symmetric_inertia.py','experiments/exchange_search.py','lean/RA18/Reflection.lean',
                 'lean/RA18/Half.lean','lean/RA18/SurplusFlat.lean','lean/RA18/Bound.lean',
                 'experiments/half_test.py','experiments/chain_budget.py','experiments/symmetric_blocks.py',
                 'experiments/flat_transfer.py','experiments/seven_dixon.py','experiments/aspect_audit.py',
                 'exchange.tex','cutoff.tex','aspect.tex','aspect_refine.tex','equal_transfer.tex','bounded.tex','ternary.tex','lean/RA18.lean','lean/Check.lean',
                 'refinement.tex','relaxed.tex','fourth.tex','descent.tex','sampling.tex','shift.tex',
                 'asymptotic.tex','contact.tex','curvature.tex','signcontact.tex','kkt.tex',
                 'sevenstress.tex','stresscor.tex','radial.tex','long.tex','derivativeLong.tex','quadratic.tex',
                 'lean/RA18/Shift.lean','lean/RA18/ShiftBernstein.lean','lean/RA18/Attainment.lean',
                 'lean/RA18/MassLimit.lean','lean/RA18/Long.lean','lean/RA18/Diagonal.lean',
                 'experiments/long_audit.py','experiments/compress_check.py','experiments/descent_check.py',
                 'experiments/signs_check.py','experiments/signcontact.py',
                 'AUDIT-LONG.md','AUDIT-SIGNS.md','AUDIT-CONTACT.md',
                 'experiments/volume_audit.py','experiments/interval_check.py','experiments/fourth.py',
                 'lean/RA18/Refinement.lean','lean/RA18/DualEquality.lean','lean/RA18/Simplex.lean',
                 'sphere.tex','near_axis.tex','stablebound.tex','stability.tex','recompress.tex','complete.tex',
                 'lean/RA18/Complete.lean','lean/RA18/Recompress.lean','lean/RA18/Stable.lean',
                 'lean/RA18/SphereScript.lean','certificates/sphere.txt','experiments/sphere/check.cpp',
                 'experiments/sphere/replay.py','experiments/sphere/search.cpp','experiments/sphere/second.cpp',
                 'experiments/plucker2matched.txt','experiments/plucker2check.py','recursive2.tex',
                 'cuts.tex','series.tex','tree-local.tex','saddle.tex','saddle-general.tex','tilted.tex',
                 'flags.tex','spin.tex','sphere_lean.tex','dualstress-neighbors.tex','plucker2ten.tex',
                 'lean/RA18/Spin.lean','lean/RA18/FlagsBound.lean','lean/RA18/Series.lean',
                 'lean/RA18/SplitEquality.lean','lean/RA18/SwitchSize.lean','lean/RA18/EqualRigid.lean',
                 'experiments/sphere/both.py','certificates/series/examples.json','experiments/series_check.py',
                 'experiments/dualstress_neighbors.py','experiments/spin.py','experiments/flag_table.py',
                 'AUDIT-VOLUME.md','README.md','RA18-update.md','REPORT.md','RESEARCH.md','certificates/ternary/flags.json'):
        if 'gtz-selection/'+name not in files:
            raise ValueError('missing '+name)
    files['SHA256SUMS']=''.join(sha256(v).hexdigest()+'  '+k+'\n' for k,v in sorted(files.items())).encode()
    return files

def run():
    files=collect()
    path=here/'RA18.zip'
    with ZipFile(path,'w') as z:
        for name,data in sorted(files.items()):
            entry=ZipInfo('RA18/'+name,(2026,12,27,0,0,0))
            entry.create_system=3
            entry.external_attr=(0o100755 if name.endswith('.sh') else 0o100644)<<16
            z.writestr(entry,data,compress_type=ZIP_DEFLATED,compresslevel=9)
    with ZipFile(path) as z:
        if z.testzip() or any(z.read('RA18/'+k)!=v for k,v in files.items()):
            raise ValueError('archive mismatch')
    print(len(files),'files in',path.name,'SHA-256',sha256(path.read_bytes()).hexdigest())

if __name__=='__main__':
    run()

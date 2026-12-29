"""Compile the pinned upstream lean4lean executable against this project's toolchain.

Input is an unmodified local git checkout of digama0/lean4lean. A temporary
copy adapts module loading to Lean 4.37's ConstMap API. Checker logic for
the declarations under replay is unchanged. The repository itself and the user's toolchain stay unchanged.
"""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import json

revision = 'd0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436'
root = Path(__file__).resolve().parents[1]
src = Path(sys.argv[1]).resolve()
def git(*args):
    return subprocess.check_output(['git','-C',str(src),*args],text=True).strip()
if git('rev-parse','HEAD') != revision or git('status','--porcelain'):
    raise SystemExit('Expected a clean upstream checkout at ' + revision)
dst = Path(tempfile.mkdtemp(prefix='tr05-replay-'))
print('Checker build',dst,flush=True)
for name in ['Lean4Lean.lean','Main.lean','LICENSE']:
    shutil.copy2(src/name, dst/name)
shutil.copytree(src/'Lean4Lean',dst/'Lean4Lean')
shutil.copy2(root/'lean-toolchain',dst/'lean-toolchain')
dep = (root/'.lake/packages/batteries').resolve()
assert dep.is_dir()
toml = (src/'lakefile.toml').read_text()
toml = toml[:toml.index('git = ')]+'path = '+json.dumps(str(dep))+'\n\n'+toml[toml.index('[[lean_lib]]'):]
(dst/'lakefile.toml').write_text(toml)
# Lean 4.37 replaces kernel SMap with ConstMap. Use Lean's own import loader
# for the *dependencies* of each module, and replay every declaration of
# that module with Lean4Lean. No edits to the type checker or replay loop.
basic = dst/'Lean4Lean/Environment/Basic.lean'
s = basic.read_text().split('def throwAlreadyImported')[0]
s = s.replace('{ stage₁ }','{}').replace('(const2ModIdx := {})','(importedExtraConsts := .empty)')
basic.write_text(s)
replay = dst/'Lean4Lean/Replay.lean'
s = replay.read_text()
start = s.index('  let (_, s) ← (importModulesCore')
end = s.index('  -- Project out the regions', start)
s = s[:start]+'''  let n ← Lean.withImportModules mod.imports {} (trustLevel := 0) fun env => do
    let mut newConstants := {}
    for name in mod.constNames, ci in mod.constants do
      newConstants := newConstants.insert name ci
    Prod.fst <$> replay { newConstants, verbose, compare, fuel } env.toKernelEnv
'''+s[end:]
s = s.replace('newConstants := env.constants.map₁,',
              'newConstants := env.constants.fold (fun m n c => m.insert n c) ({} : Std.HashMap Name ConstantInfo),')
replay.write_text(s)
# Lean now stores the proof of strict decrease directly, without the
# auxiliary theorem that used to take a superfluous second Nat argument.
# Keep the upstream primitive self-tests enabled.
primitive = dst/'Lean4Lean/Primitive.lean'
s = primitive.read_text()
s = s.replace('open private Nat.bitwise._unary._proof_1 in Nat.bitwise._unary in\n','')
s = s.replace('mkApp3 q(Nat.bitwise._unary._proof_1) n m','mkApp2 q(@Nat.bitwise_rec_lemma) n')
primitive.write_text(s)
env = {**os.environ,'LEAN_NUM_THREADS':'1'}
subprocess.run(['lake','build','lean4lean'],cwd=dst,env=env,check=True)
print(dst/'.lake/build/bin/lean4lean')

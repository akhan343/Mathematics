"""Convert all unreduced high-degree trees to checked statements."""
from ast import literal_eval
from collections import Counter
from pathlib import Path
import sys,json
from forest import opening,emit_module
from route import solve
from leaves import inventory
from make import log

sys.path.insert(0,'code')
import binary_orbit

old=Path('certificates/orbits')
patch={(6,25,1540):368,(6,70,340561):29189,(8,28,19305):5514}

def targets():
    src=Path('lean/TR31/Layered.lean').read_text()
    return literal_eval(src.split('def remaining : List Job := ')[1].split(']')[0]+']')

def direct(p,n,s):
    return n<=(18 if p==6 else 17)

def main():
    out=Path('lean/TR31/High')
    keys={k:i for i,k in enumerate(sorted(inventory()))}
    fresh={}
    body=[]
    for p,n,s in targets():
        if direct(p,n,s):continue
        if (p,n,s) in patch:
            t=patch[p,n,s]
            A,B,C,L,R=opening(p,n,s,0,t)
            data=[0,solve(L),solve(R),t]
        else:
            data=json.loads((old/f'{p}_{n}_{s}.json').read_text())
        idx=set()
        def leaf(k):
            if k in keys:
                i=keys[k]
                idx.add(i)
                return f'TR31.Binary.Leaf{i:04d}', f'TR31.Binary.Leaves{i//10*10:04d}'
            i=fresh.setdefault(k,len(fresh))
            return f'TR31.Binary.Patch{i:04d}', f'TR31.High.Patch{i//10*10:04d}'
        from forest import root_body
        root_body(p,n,s,data,leaf,set())
        body.append((max(idx,default=-1),p,n,s,data))
    print('existing',len(keys),'extra',len(fresh),'cases',len(body),flush=True)
    out.mkdir(exist_ok=True,parents=True)
    order=sorted(body)
    for first in range(0,len(order),4):
        batch=[r[1:] for r in order[first:first+4]]
        emit_module(out/f'Case{first:04d}.lean',batch,leaf)
        print('case',first,[r[0] for r in order[first:first+4]],flush=True)
    join(out,order)
    ks=list(fresh)
    for i in range(0,len(ks),10):
        txt=binary_orbit.HEADER
        for j in range(i,min(i+10,len(ks))):
            a,n,g=ks[j]
            profile,mat,nz=binary_orbit.solve(a,n,g)
            txt+=binary_orbit.theorem(j,a,n,g,mat).replace('Leaf','Patch')
            print('patch',j,a,n,len(g),sum(map(len,g)),profile,nz,flush=True)
        out.joinpath(f'Patch{i:04d}.lean').write_text(txt+'end TR31.Binary\n')

def join(out,order):
    imports=''.join(f'public import TR31.High.Case{i:04d}\n' for i in range(0,len(order),4))
    text='module\n'+imports+'''public import TR31.Layered

/- Emitted by code/orbit/high.py. -/
@[expose] public section
namespace TR31.Forest.High
open Layered
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

def small (p n : ℕ) := decide ((p=6 ∧ n≤18) ∨ (p=7 ∨ p=8) ∧ n≤17)

def Outstanding (_r : Rules) (l : List Job) :=
  ∀ j ∈ l, Goal j.1 j.2.1 j.2.2

private theorem cons (r : Rules) {p n s : ℕ} {l : List Job} (h : Goal p n s)
    (t : Outstanding r l) : Outstanding r ((p,n,s)::l) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl | hx
  · exact h
  · exact t _ hx

private theorem nil (r : Rules) : Outstanding r [] := by simp [Outstanding]

'''
    jobs=[j for j in targets() if not direct(*j)]
    names=[]
    for k in range(0,len(jobs),15):
        name=f'jobs{k}'
        names.append(name)
        part=jobs[k:k+15]
        text+=f'def {name} : List Job := {part}\n'
        text+=f'private theorem done{k} (r : Rules) : Outstanding r {name} :=\n  '
        text+=''.join(f'cons r (r_{p}_{n}_{s} r) (\n  ' for p,n,s in part)
        text+='nil r'+')'*len(part)+'\n\n'
    text+='''private theorem combine (r : Rules) {u v : List Job} (a : Outstanding r u)
    (b : Outstanding r v) : Outstanding r (u++v) := by
  intro j hj
  exact (List.mem_append.mp hj).elim (a j) (b j)

'''
    text+='def allJobs := '+ ' ++ '.join(names)+'\n\n'
    text+='private theorem complete (r : Rules) : Outstanding r allJobs :=\n  '
    text+='combine r ('*(len(names)-1)+'done0 r)' + ''.join(f' (done{k} r)'+(')' if k+15<len(jobs) else '') for k in range(15,len(jobs),15))+'\n\n'
    text+='''theorem cover (r : Rules) (p N s : ℕ) (hp : 6 ≤ p) (hn : 2*p ≤ N)
    (h : N < Large.cutoff p) (hs : s=criticalLow p N ∨ s=criticalHigh p N)
    (hbig : small p N = false) : Goal p N s := by
  by_cases hm : (p,N,s) ∈ remaining
  · have e : remaining.filter (fun j => !small j.1 j.2.1) = allJobs := by decide +kernel
    exact complete r (p,N,s) (e ▸ List.mem_filter.mpr ⟨hm,by simp [hbig]⟩)
  · exact Layered.cover p N s hp hn h hs hm

#print axioms cover
end TR31.Forest.High
'''
    out.joinpath('Join.lean').write_text(text)

if __name__=='__main__':main()


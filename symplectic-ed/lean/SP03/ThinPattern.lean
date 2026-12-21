module
public import SP03.ThinVertex

/-! An all-rank coordinate family with six fewer retained entries per extra pair than the full lower block triangle. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Thin
open Matrix Pencil
variable {m : ℕ} {d : Idx m → ℂ} {Y : ComplexMat m}
variable {i j k l : Fin m}


def setAside (i j : Idx m) : Prop :=
  match (halfIdx j).val with
  | 0 => i.isLeft ≠ j.isLeft
  | 1 => j.isLeft=false
  | 2 => i.isLeft=false
  | _ => True

instance (i j : Idx m) : Decidable (setAside i j) := by
  unfold setAside
  split <;> infer_instance

def keep (m : ℕ) : Finset (Entry m) :=
  Finset.univ.filter (fun p => p.1=p.2 ∨
    (3 ≤ (halfIdx p.1).val ∧ (halfIdx p.2).val < (halfIdx p.1).val ∧ setAside p.1 p.2))

theorem kept (s t : Idx m) : (s,t)∈keep m ↔
    s=t ∨ (3 ≤ (halfIdx s).val ∧ (halfIdx t).val < (halfIdx s).val ∧ setAside s t) := by
  simp [keep]

theorem diag_kept (s : Idx m) : (s,s)∈keep m := (kept s s).mpr (Or.inl rfl)

theorem inner (h : ∀ s t, (s,t)∈keep m → Y s t=0) (e : Edge Y i j)
    (p : 3 ≤ j.val) (q : j.val < i.val) : False := by
  obtain ⟨b,t,rfl,n⟩ := e
  apply n
  apply h
  apply (kept _ _).mpr
  refine Or.inr ⟨by rw [(hh _ _).1]; omega,by rw [(hh _ _).1]; exact q,?_⟩
  unfold setAside
  split <;> first | trivial | omega

theorem thin_network (a : AlgebraicIndependent ℚ d) (g : Direction d Y)
    (h : ∀ s t, (s,t)∈keep m → Y s t=0) (e : Edge Y i j) : i.val<3 := by
  by_contra! b
  let f : Fin m := ⟨0,by omega⟩
  let k : Fin m := ⟨1,by omega⟩
  let l : Fin m := ⟨2,by omega⟩
  have v : Distinct i f k l := by constructor <;> simp [f,k,l,Fin.ext_iff] <;> omega
  have z : Pattern Y i f k l := by
    constructor
    · constructor <;> apply h <;> rw [kept] <;> right <;> exact ⟨b,by simp [f,halfIdx]; omega,by simp [f,setAside,halfIdx]⟩
    · constructor <;> apply h <;> rw [kept] <;> right <;> exact ⟨b,by simp [k,halfIdx]; omega,by simp [k,setAside,halfIdx]⟩
    · constructor <;> apply h <;> rw [kept] <;> right <;> exact ⟨b,by simp [l,halfIdx]; omega,by simp [l,setAside,halfIdx]⟩
    intro t p q u w
    have n : 3 ≤ t.val := by simp [f,k,l,Fin.ext_iff] at p q u; omega
    have ne := w.ne g
    rcases lt_or_gt_of_ne ne with c|c
    · exact inner h (w.back a g) b c
    · exact inner h w n c
  exact vertex a g v z _ e

theorem clear (a : AlgebraicIndependent ℚ d) : ClearAt (keep m) (diagonal d) := by
  intro Y c u v h
  by_contra n
  rw [diagonal_transpose] at v
  have b : ∀ i, Y i i=0 := fun i => h _ _ (diag_kept i)
  have g : Direction d Y := ⟨n,c,u,v,b,zero_mate a u v,two_rows a u v b n⟩
  exact no_network a g fun {_ _} p =>
    ⟨p.ne g,Or.inl ⟨thin_network a g h p,thin_network a g h (p.back a g)⟩⟩

theorem length {D : ComplexMat m} (a : Sample (keep m) D) :
    Module.Finite ℂ (PrimeFiber.AlgebraAt D) ∧
    Module.finrank ℂ (PrimeFiber.AlgebraAt D)=edDegree m := by
  obtain ⟨U,t,_⟩ := witnesses m
  have k := t.comp (fun i : Idx m => (i,i)) (fun _ _ h => congrArg Prod.fst h)
  apply coordinate_specialization a (clear k)
  intro i j q
  exact diagonal_apply_ne _ (fun e => q (e ▸ diag_kept _))

theorem fourteen : (keep 4).card=14 := by decide +kernel

end SP03.Series.Gauge.Plane.Pole.Thin

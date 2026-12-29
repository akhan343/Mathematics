module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
@[expose] public section
namespace RA17.Bands
abbrev CMat (d : ℕ) := Matrix (Fin (d+1)) (Fin (d+1)) ℂ
abbrev Slot (d : ℕ) := Fin (2*d+1) × Fin 3 × Fin (d+1)
def flip {d : ℕ} (s : Slot d) : Slot d := (s.1.rev,s.2.1,s.2.2.rev)
def budget (d p z : ℕ) : ℕ :=
  if z = d then 3 else if z = 0 ∨ z = 2*d ∨ z = d-p ∨ z = d+p then 1 else 2
def sample {d : ℕ} (q : Slot d → ℂ) (A : CMat d) (z : Fin (2*d+1)) (l : Fin 3) : ℂ :=
  ∑ i : Fin (d+1), ∑ j : Fin (d+1), if i.val+j.val=z.val then q (z,l,i) * A i j else 0
def Valid {d : ℕ} (p : ℕ) (q : Slot d → ℂ) (A : CMat d) : Prop :=
  ∀ (z : Fin (2*d+1)) (l : Fin 3), l.val < budget d p z.val → sample q A z l = 0
noncomputable def supp {d : ℕ} (A : CMat d) : Finset ℕ :=
  (Finset.univ.filter fun x : Fin (d+1) × Fin (d+1) => A x.1 x.2 ≠ 0).image
    (fun x => x.1.val+x.2.val)
theorem mem_supp {d : ℕ} {A : CMat d} {z : ℕ} : z ∈ supp A ↔
    ∃ i j, A i j ≠ 0 ∧ i.val+j.val = z := by
  simp [supp]

end RA17.Bands

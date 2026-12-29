module

public import RA17.Bands.Defs

/-! The signed tests for seven-square matrices. -/
@[expose] public section
namespace RA17.Seven
noncomputable section

abbrev Mat7 := Bands.CMat 6
abbrev Key := Fin 13 × Fin 5 × Fin 7
def reflect (s : Key) : Key := (s.1.rev,s.2.1,s.2.2.rev)
def idx (i j : Fin 7) : Fin 13 := ⟨i.val+j.val,by omega⟩
def quota (z : Fin 13) : ℕ :=
  ![1,2,2,3,4,5,5,5,4,3,2,2,1] z
def sample (q : Key → ℂ) (A : Mat7) (z : Fin 13) (l : Fin 5) : ℂ :=
  ∑ i, ∑ j, if idx i j = z then q (z,l,i)*A i j else 0
def Valid (q : Key → ℂ) (A : Mat7) : Prop :=
  ∀ z (l : Fin 5), l.val < quota z → sample q A z l = 0
def support (A : Mat7) : Finset (Fin 13) :=
  (Finset.univ.filter fun x : Fin 7 × Fin 7 => A x.1 x.2 ≠ 0).image
    (fun x => idx x.1 x.2)
theorem mem_support {A : Mat7} {z : Fin 13} : z ∈ support A ↔
    ∃ i j, A i j ≠ 0 ∧ idx i j = z := by simp [support]

abbrev Perm := Fin 7 ≃ Fin 7
def band (U V : Perm) (T : Finset (Fin 13)) (z : Fin 13) : Finset (Fin 7 × Fin 7) :=
  Finset.univ.filter fun x => idx x.1 x.2 ∈ T ∧ idx (U x.1) (V x.2) = z
def cost (U V : Perm) (T : Finset (Fin 13)) : ℕ :=
  ∑ z, min 4 (band U V T z).card

def moment (U V : Perm) (T : Finset (Fin 13)) (A : Mat7) (z : Fin 13) (l : ℕ) : ℂ :=
  ∑ x ∈ band U V T z, ((x.1.val : ℂ)^l)*A x.1 x.2
end
end RA17.Seven

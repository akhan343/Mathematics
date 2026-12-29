module

public import RA17.Bands.Defs
public import Mathlib

/-! Signed-band tests for corank three. The side length is D+1. -/
@[expose] public section
namespace RA17.C3
noncomputable section
open Finset
abbrev Z (D : ℕ) := Fin (2*D+1)
abbrev I (D : ℕ) := Fin (D+1)
abbrev Key (D : ℕ) := Z D × I D × I D
variable {D : ℕ}
def reflect (s : Key D) : Key D := (s.1.rev,s.2.1,s.2.2.rev)
def idx (i j : Fin (D+1)) : Fin (2*D+1) := ⟨i.val+j.val, by omega⟩
def middle (D : ℕ) : Fin (2*D+1) := ⟨D,by omega⟩
def off (z : Fin (2*D+1)) : ℕ := Nat.dist z.val D
def gain (t : ℕ) : ℕ := if t=0 ∨ t=1 then 2 else if t=2 ∨ t=4 then 1 else 0
def quota (z : Fin (2*D+1)) := D+1 - off z - gain (off z)
def need (T : Finset (Fin (2*D+1))) := ∑ z ∈ T, quota z
def sample (q : Key D → ℂ) (A : Bands.CMat D) (z : Z D) (l : I D) : ℂ :=
  ∑ i, ∑ j, if idx i j = z then q (z,l,i)*A i j else 0
def Valid (q : Key D → ℂ) (A : Bands.CMat D) : Prop :=
  ∀ z (l : Fin (D+1)), l.val < quota z → sample q A z l = 0
def support (A : Bands.CMat D) : Finset (Fin (2*D+1)) :=
  (Finset.univ.filter fun x : Fin (D+1) × Fin (D+1) => A x.1 x.2 ≠ 0).image
    (fun x => idx x.1 x.2)
theorem mem_support {A : Bands.CMat D} {z : Z D} : z ∈ support A ↔
    ∃ i j, A i j ≠ 0 ∧ idx i j = z := by simp [support]
abbrev Perm (D : ℕ) := Fin (D+1) ≃ Fin (D+1)
def band (U V : Perm D) (T : Finset (Z D)) (z : Z D) : Finset (I D × I D) :=
  Finset.univ.filter fun x => idx x.1 x.2 ∈ T ∧ idx (U x.1) (V x.2) = z
def cost (U V : Perm D) (T : Finset (Z D)) : ℕ :=
  ∑ z, min (D-2) (band U V T z).card
def moment (U V : Perm D) (T : Finset (Z D)) (A : Bands.CMat D) (z : Z D) (l : ℕ) : ℂ :=
  ∑ x ∈ band U V T z, ((x.1.val : ℂ)^l)*A x.1 x.2
end
end RA17.C3

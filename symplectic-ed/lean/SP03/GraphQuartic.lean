module
public import SP03.GraphSpecialization
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.FieldTheory.Finite.Extension

/-! The specialized distance quartic for the datum diag(1,2).
Degree-preserving reduction is certified by the finite-field test. -/
@[expose] public section
noncomputable section
namespace SP03.Sample.Plane
open Polynomial

def binary : Polynomial (ZMod 2) := X^4+X^3+X^2+X+1

theorem two_zero : (2:Polynomial (ZMod 2))=0 := by
  simpa using (CharP.cast_eq_zero (Polynomial (ZMod 2)) 2)

theorem binary_irreducible : Irreducible binary := by
  have d : binary.natDegree=4 := by unfold binary; compute_degree!
  rw [irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime (by omega),d,
    Nat.card_eq_fintype_card,ZMod.card]
  constructor
  · refine ⟨X*(X-1)*(X^10+X^5+1),?_⟩
    norm_num [binary]
    ring
  · intro m h ne
    have l := Nat.le_of_dvd (by decide) h
    have t : m=1 ∨ m=2 := by interval_cases m <;> norm_num at *
    rcases t with rfl|rfl
    · refine ⟨1,X^2+1,?_⟩
      calc
        _ = 1+2*(X^4+X^2) := by unfold binary; norm_num; ring
        _ = 1 := by rw [two_zero,zero_mul,add_zero]
    · refine ⟨X^3+X+1,X^3+X^2,?_⟩
      calc
        _ = 1+2*(X^7+X^6+X^5+X^4+X^3+X^2+X) := by unfold binary; norm_num; ring
        _ = 1 := by rw [two_zero,zero_mul,add_zero]

def special (R : Type) [CommRing R] : Polynomial R :=
  X^4+(-15*X^3+31*X^2-45*X+9)

theorem special_degree : (special ℚ).natDegree=4 := by unfold special; compute_degree!

theorem special_irreducible : Irreducible (special ℚ) := by
  have l : (special ℤ).Monic := monic_X_pow_add (by compute_degree!)
  have e : (special ℤ).map (Int.castRingHom ℚ)=special ℚ := by simp [special]
  rw [← e,← IsPrimitive.Int.irreducible_iff_irreducible_map_cast l.isPrimitive]
  apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ l
  have k : (special ℤ).map (Int.castRingHom (ZMod 2))=binary := by
    calc
      _ = binary + 2*(-8*X^3+15*X^2-23*X+4) := by simp [special,binary]; ring
      _ = binary := by rw [two_zero,zero_mul,add_zero]
  rw [k]
  exact binary_irreducible

end SP03.Sample.Plane
end

module
public import SP03.CensusFree

/-! An exact reduction to at most 96 orbits. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Census
open Matrix PrimeLift PrimeFiber Matching

open Series.Gauge.Plane.Pole
variable {m n : ℕ} {d : Idx m → ℂ}

variable {a : D}
instance : AddAction G (OpenPts a) where
  vadd g X := ⟨g +ᵥ X.val,by
    intro k t
    apply X.property
    rw [← fixed_iff]
    have u := (fixed_iff k (g +ᵥ X.val)).mpr t
    rw [← add_vadd,add_comm,add_vadd] at u
    exact (AddAction.injective g) u⟩
  zero_vadd X := Subtype.ext (zero_vadd G X.val)
  add_vadd g h X := Subtype.ext (add_vadd g h X.val)

abbrev Classes (a : D) := Quotient (AddAction.orbitRel G (OpenPts a))

theorem acts_freely {X : OpenPts a} {g : G} (h : g +ᵥ X=X) : g=0 :=
  X.property g ((fixed_iff _ X.val).mp (congrArg Subtype.val h))

theorem sizes (h : AlgebraicIndependent ℚ a) : Nat.card (OpenPts a) = Nat.card (Classes a)*4 := by
  classical
  let := finite_diag (by decide) h
  let := Fintype.ofFinite (OpenPts a)
  let := Fintype.ofFinite (Classes a)
  have z (g : G) : Fintype.card (AddAction.fixedBy (OpenPts a) g) =
      if g=0 then Fintype.card (OpenPts a) else 0 := by
    split
    · subst g
      exact Fintype.card_congr (Equiv.subtypeUnivEquiv (fun x => zero_vadd G x))
    · apply Fintype.card_eq_zero_iff.mpr
      exact ⟨fun X => ‹g≠0› (acts_freely (X:=X.val) X.property)⟩
  have k := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup G (OpenPts a)
  simp only [z,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    show Fintype.card G=4 by decide] at k
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact k

theorem census (h : AlgebraicIndependent ℚ a) :
    Nat.card (Fiber a)=160+Nat.card (Classes a)*4 := by rw [exceptional h,sizes h]

theorem minimum (h : AlgebraicIndependent ℚ a) : 96 ≤ Nat.card (Classes a) := by
  have t := lower Packets.three (by decide) h
  rw [census h] at t
  omega

theorem orbit_test (h : AlgebraicIndependent ℚ a) :
    GenericCount 3 544 ↔ Nat.card (Classes a)≤96 := by
  rw [three_iff h,census h]
  omega

theorem gap : GenericCount 3 544 ∨ 548 ≤ edDegree 3 := by
  obtain ⟨d,h,_,_⟩ := independent_on_open (P:=fun _ : D => True)
    ⟨1,one_ne_zero,fun _ _ => trivial⟩
  have t := upper (by decide) h
  rw [census h] at t
  rw [orbit_test h]
  omega

end SP03.Triple.Census

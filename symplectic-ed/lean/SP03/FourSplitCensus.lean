module
public import SP03.FourSplitOrbits

/-! Unconditional regular-point census and orbit counts. No assertion of finiteness at other points. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

theorem card_free {G V : Type} [AddCommGroup G] [Fintype G] [Finite V] [AddAction G V]
    (a : ∀ (x : V) (g : G), g +ᵥ x=x → g=0) :
    Nat.card V=Fintype.card G * Nat.card (Quotient (AddAction.orbitRel G V)) := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite (Quotient (AddAction.orbitRel G V))
  have z (g : G) : Fintype.card (AddAction.fixedBy V g) =
      if g=0 then Fintype.card V else 0 := by
    split
    · subst g; exact Fintype.card_congr (Equiv.subtypeUnivEquiv (fun x => zero_vadd G x))
    · apply Fintype.card_eq_zero_iff.mpr
      exact ⟨fun X => ‹g≠0› (a X.val _ X.property)⟩
  have k := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup G V
  simp only [z,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at k
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,mul_comm]
  exact k

abbrev SOrbits (d : I₄ → ℂ) := Quotient (AddAction.orbitRel Masks (SymReg d))
abbrev ROrbits (d : I₄ → ℂ) := Quotient (AddAction.orbitRel Big (Rest d))

def number (d : I₄ → ℂ) := 4 * Nat.card (SOrbits d) + Nat.card (ROrbits d)

theorem census_regular (v : AlgebraicIndependent ℚ d) :
    Nat.card (Reg d)=7360 + 16 * number d := by
  have t : Nat.card (SymReg d) = 8 * Nat.card (SOrbits d) := card_free sym_free
  have s : Nat.card (Rest d) = 16 * Nat.card (ROrbits d) := card_free big_free
  rw [partition_reg v,partition_free v,t,s,number]
  ring

theorem orbit_bounds (v : AlgebraicIndependent ℚ d) :
    32 ≤ number d ∧ 7360 + 16 * number d ≤ edDegree 4 := by
  have h := reg_bounds v
  rw [census_regular v] at h
  omega

open Series.Gauge.Plane.Pole
theorem orbit_test (v : AlgebraicIndependent ℚ d) (e : EdIntegral (diagonal d))
    (s : ∀ x : Fiber d, Function.Injective (linOp (diagonal d) x.val))
    {U : ComplexMat 4} (a : AlgebraicIndependent ℚ (flat U)) (c : Series.Flags.Choices U) :
    Merge.Integral c ↔ number d = 1502 := by
  let g : Reg d ≃ Fiber d := ⟨fun x => ⟨_,x.property.1⟩,fun x => ⟨_,x.property,s x⟩,
    fun _ => rfl,fun _ => rfl⟩
  obtain ⟨p⟩ := regular_specialization e (fun X h => s ⟨X,h⟩)
  have k := Nat.card_congr (g.trans p)
  rw [census_regular v,Nat.card_fin] at k
  rw [Merge.Pack.integral_iff_degree a c,generic_iff_degree]
  omega

end SP03.Triple.FourSplit
end

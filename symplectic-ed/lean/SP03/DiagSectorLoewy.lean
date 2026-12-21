module
public import SP03.DiagSectorNil

/-! The nilpotency exponent is bounded by the normalized singular length. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit.Diagonal
open Matrix Matching Census PrimeLift PrimeFiber Module
variable {d : I₄ → ℂ} {n : ℕ}

theorem same_points (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d))
    (e : Nat.card (Reg d) = Nat.card (Fiber d)) : defect d = 0 := by
  let := Fintype.ofFinite (Reg d)
  let := Fintype.ofFinite (Fiber d)
  let s : Reg d → Fiber d := fun Y => ⟨Y.val,Y.property.1⟩
  have b : Function.Bijective s := by
    apply (Fintype.bijective_iff_injective_and_card s).mpr
    exact ⟨fun _ _ h => Subtype.ext (congrArg (fun X : Fiber d => X.val) h),by
      rwa [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]⟩
  have all (Y : M) (h : critical (diagonal d) Y) : Good d Y := by
    obtain ⟨Z,a⟩ := b.2 ⟨Y,h⟩
    exact (show Z.val = Y from congrArg Subtype.val a) ▸ Z.property
  have reg : Regular (diagonal d) := by
    intro Y h
    have g := all Y ((Series.Gauge.Plane.Pole.complex_equations _ _).mpr h)
    exact (SP03.Odd.Split.regular g.1 g.2).2
  have z : residual d=⊥ := by
    apply eq_bot_iff.mpr
    intro x h
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (PrimeFiber.regular_membership reg p).mpr
    intro Y t
    exact mem.mp h ⟨Y,all Y ((Series.Gauge.Plane.Pole.complex_equations _ _).mpr t)⟩
  have p := residual_length v f
  rw [z,finrank_bot] at p
  omega

theorem singular_count (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    Nat.card (Fiber d) = Nat.card (Reg d) + 32 * (defect d - jets d 1) := by
  let := Series.Gauge.Plane.Pole.finite_length f
  have t := residual_dim d
  rw [residual_length v f] at t
  have p := count_points v f
  have k : Nat.card (Reg d) ≤ Nat.card (Fiber d) :=
    Nat.card_le_card_of_injective (fun Y : Reg d => (⟨_,Y.property.1⟩ : Fiber d))
      (fun _ _ h => Subtype.ext (congrArg (fun X : Fiber d => X.val) h))
  omega

theorem strict_powers {R : Type} [CommRing R] (I : Ideal R) (h : IsNilpotent I)
    {k : ℕ} (nz : I^k ≠ 0) : I^(k+1) < I^k := by
  refine lt_of_le_of_ne (Ideal.pow_le_pow_right (Nat.le_succ k)) ?_
  intro e
  have a (j : ℕ) : I^(k+j)=I^k := by
    induction j with
    | zero => rfl
    | succ j ih => rw [← Nat.add_assoc,pow_succ,ih,← pow_succ,e]
  obtain ⟨j,z⟩ := h
  exact nz ((a j).symm.trans (pow_eq_zero_of_le (Nat.le_add_left j k) z))

theorem layer_drop (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d))
    {k : ℕ} (p : k ≠ 0) (nz : (nilradical (A d))^k ≠ 0) :
    jets d (k+1) < jets d k := by
  let := Series.Gauge.Plane.Pole.finite_length f
  let := IsArtinianRing.of_finite ℂ (A d)
  have e : layer d (k+1) < layer d k :=
    (Submodule.restrictScalars_lt ℂ).mpr
      (strict_powers _ (IsArtinianRing.isNilpotent_nilradical _) nz)
  have w := Submodule.finrank_lt_finrank_of_lt e
  rw [layer_length v f (Nat.succ_ne_zero k),layer_length v f p] at w
  change 32 * jets d (k+1) < 32 * jets d k at w
  omega

theorem exponent (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d))
    {k : ℕ} (p : k>0) (h : defect d ≤ k) : (nilradical (A d))^k=0 := by
  by_contra nz
  let := Series.Gauge.Plane.Pole.finite_length f
  have first : jets d 1 < k := by
    by_cases t : defect d = 0
    · have a := residual_dim d
      rw [residual_length v f,t] at a
      have c := count_points v f
      have w := singular_count v f
      omega
    have w := singular_count v f
    have ne : Nat.card (Reg d) ≠ Nat.card (Fiber d) := fun e => t (same_points v f e)
    omega
  have j (r : ℕ) (hr : r ≤ k) (pr : r>0) : jets d r + r ≤ jets d 1 + 1 := by
    induction r with
    | zero => omega
    | succ i ih =>
      by_cases q : i = 0
      · rw [q]
      have m := ih (by omega) (by omega)
      have a := layer_drop v f q (fun z => nz (pow_eq_zero_of_le (by omega : i ≤ k) z))
      omega
  have g := j k le_rfl p
  have w := layer_drop v f (Nat.ne_of_gt p) nz
  omega

end SP03.Triple.FourSplit.Diagonal
end

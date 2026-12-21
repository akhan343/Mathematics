module
public import SP03.MarkPower

/-! Membership of the fourth powers in the original ideal over the prime field. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Cut.Verify


open MvPolynomial Matrix PrimeFiber PrimeLift

theorem at_ideal {m : ℕ} {R : Type} [CommRing R] (U : Mat m ℤ) (S : Set (Entry m)) :
    let M := idealOf S (liftZ U R)
    let f := Ideal.Quotient.mk M
    Cone S (liftZ U (PrimeFiber.Pol m R ⧸ M)) (f.mapMatrix (PrimeFiber.generic m R)) := by
  intro M f
  let Z := PrimeFiber.generic m R
  let A := constMat (liftZ U R)
  have t (L : Mat m (PrimeFiber.Pol m R)) : f.mapMatrix Lᵀ=(f.mapMatrix L)ᵀ := rfl
  have a : f.mapMatrix A=liftZ U (PrimeFiber.Pol m R ⧸ M) := by
    change (f.comp (MvPolynomial.C (σ:=Entry m))).mapMatrix (liftZ U R)=_
    rw [lift_map]
  constructor
  · rw [← map_quad]
    ext i j
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (.inl (.inl (.inl (.inl ⟨(i,j),rfl⟩)))))
  · rw [← t,← map_quad]
    ext i j
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (.inl (.inl (.inl (.inr ⟨(i,j),rfl⟩)))))
  · rw [← a,← map_lin]
    ext i j
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (.inl (.inl (.inr ⟨(i,j),rfl⟩))))
  · rw [← a,← t,← t,← map_lin]
    ext i j
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (.inl (.inr ⟨(i,j),rfl⟩)))
  · intro i j e
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (.inr ⟨(i,j),e,rfl⟩))

theorem certificate : Cut.Check := by
  let : Fact (Nat.Prime p) := ⟨by norm_num [p]⟩
  let M := idealOf support (liftZ witness (ZMod p))
  let K := PrimeFiber.Pol 4 (ZMod p) ⧸ M
  let f := Ideal.Quotient.mk M
  rintro ⟨i,j⟩
  change X (i,j)^4 ∈ M
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rcases subsingleton_or_nontrivial K with a|a
  · exact Subsingleton.elim _ _
  let g : ZMod p →+* K := f.comp MvPolynomial.C
  have ch : CharP K p := by
    constructor
    intro n
    rw [← map_natCast g,← map_zero g,g.injective.eq_iff,CharP.cast_eq_zero_iff (ZMod p) p]
  rw [map_pow]
  exact fourth (at_ideal (R:=ZMod p) witness support) i j

end SP03.Series.Gauge.Plane.Pole.Cut.Verify

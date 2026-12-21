module
public import SP03.SmallSymmetry
public import SP03.CentreParity
public import SP03.DiagonalNear

/-! A fixed direction for complex conjugation followed by the two factors of J. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Matrix Complex

variable {m : ℕ} {U V : ComplexMat m}

theorem fixed_exceptions (p : MvPolynomial (Entry m) ℂ)
    (hu : MvPolynomial.eval (flat U) p ≠ 0) :
    Set.Finite {t : ℂ | MvPolynomial.eval (flat (fixedLine U t)) p = 0} := by
  let q (i : Entry m) : Polynomial ℂ :=
    Polynomial.C (flat U i/2 + flat (twist U) i/2) +
      Polynomial.C (I*flat U i/2 - I*flat (twist U) i/2) * Polynomial.X
  let g := MvPolynomial.aeval q p
  have ev (t : ℂ) : g.eval t = MvPolynomial.eval (flat (fixedLine U t)) p := by
    unfold g
    clear hu g
    induction p using MvPolynomial.induction_on with
    | C c => simp [Polynomial.algebraMap_eq]
    | add a b ha hb => simp only [map_add,Polynomial.eval_add,ha,hb]
    | mul_X a i ha =>
      rw [map_mul,MvPolynomial.aeval_X,Polynomial.eval_mul,ha,map_mul,MvPolynomial.eval_X]
      congr 1
      simp [q,fixedLine,flat,Matrix.smul_apply]
      ring
  have e : fixedLine U (-I) = U := by
    simp [fixedLine,Complex.I_mul_I,show (1+1:ℂ)=2 by norm_num]
  have ne : g ≠ 0 := by
    intro z
    apply hu
    rw [← e,← ev,z,Polynomial.eval_zero]
  exact (Polynomial.finite_setOfPred_isRoot ne).subset (fun t b =>
    (ev t).trans b)

theorem independent_fixed (a : AlgebraicIndependent ℚ (flat U)) :
    ∃ V : ComplexMat m, twist V=V ∧ AlgebraicIndependent ℚ (flat V) := by
  classical
  have : Countable (MvPolynomial (Entry m) ℚ) :=
    (AddMonoidAlgebra.coeff_injective (R:=ℚ) (M:=Entry m →₀ ℕ)).countable
  let B := {p : MvPolynomial (Entry m) ℚ // p ≠ 0}
  let q (p : B) := MvPolynomial.map (algebraMap ℚ ℂ) p.val
  let bad (p : B) := {t : ℂ | MvPolynomial.eval (flat (fixedLine U t)) (q p) = 0}
  have fin (p : B) : (bad p).Finite := by
    apply fixed_exceptions
    intro e
    apply p.property
    apply algebraicIndependent_iff.mp a
    simpa only [q,MvPolynomial.eval_map,MvPolynomial.aeval_def] using e
  have sm : (⋃ p, bad p).Countable := Set.countable_iUnion fun p => (fin p).countable
  obtain ⟨t,h⟩ : ∃ t : ℝ, t ∉ (Complex.ofReal ⁻¹' ⋃ p, bad p) := by
    by_contra! all
    exact Set.not_countable_univ ((sm.preimage Complex.ofReal_injective).mono
      (fun t _ => all t))
  refine ⟨fixedLine U t,line_fixed U t,algebraicIndependent_iff.mpr fun p e => ?_⟩
  by_contra n
  apply h
  apply Set.mem_iUnion.mpr
  refine ⟨⟨p,n⟩,?_⟩
  change MvPolynomial.eval (flat (fixedLine U t)) (q ⟨p,n⟩)=0
  simpa only [q,MvPolynomial.eval_map,MvPolynomial.aeval_def] using e

theorem along_scale (f : ℂ ≃+* ℂ) (U : ComplexMat m) :
    (extend_coeff f).mapMatrix (scale (datum U)) = scale (datum (f.mapMatrix U)) := by
  ext i j : 1
  change extend_coeff f (parameter * HahnSeries.C (U i j)) =
    parameter * HahnSeries.C (f (U i j))
  rw [map_mul,preserves_parameter]
  congr 1
  ext q
  rw [coeff_extend]
  change f ((HahnSeries.single (0:ℚ) (U i j)).coeff q) =
    (HahnSeries.single (0:ℚ) (f (U i j))).coeff q
  simp only [HahnSeries.coeff_single]; split <;> simp

theorem at_part (f : ℂ ≃+* ℂ) (X : Mat m F) (q : ℚ) :
    part q ((extend_coeff f).mapMatrix X) = f.mapMatrix (part q X) :=
  Matrix.ext fun i j => coeff_extend _ (X i j) _

theorem finite_escape (a : AlgebraicIndependent ℚ (flat U)) : Finite (Escaping U) := by
  obtain ⟨v⟩ := size a
  let := Fintype.ofEquiv _ v.symm
  infer_instance

theorem pole_independent (a : AlgebraicIndependent ℚ (flat U))
    (b : AlgebraicIndependent ℚ (flat V)) (r : ℕ) : poles U r = poles V r := by
  obtain ⟨f,c⟩ := conjugate a b
  have d : f.mapMatrix U=V := Matrix.ext fun i j => c (i,j)
  let g : Entire U ≃ Entire V :=
    Equiv.subtypeEquiv (extend_coeff f).mapMatrix.toEquiv (fun X => by
      change critical _ _ ↔ critical _ ((extend_coeff f).mapMatrix X)
      rw [transport (extend_coeff f),along_scale,d])
  let h : Escaping U ≃ Escaping V := Equiv.subtypeEquiv g (fun x => by
    change ¬low 0 x.val ↔ ¬low 0 ((extend_coeff f).mapMatrix x.val)
    simp only [low_iff,at_part,map_eq_zero_iff _ f.mapMatrix.injective])
  apply Nat.card_congr
  refine Equiv.subtypeEquiv h (fun x => ?_)
  change _ ↔ (part (-1) ((extend_coeff f).mapMatrix x.val.val)).rank = r
  rw [at_part,preserves_rank]

end SP03.Series.Small
end

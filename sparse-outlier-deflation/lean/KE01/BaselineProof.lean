import KE01.RefineScalar

/-! # Holden's polynomial comparison for an arbitrary singular-value tail

The actual algorithm uses only the conjugate-gradient iteration. An
annihilating polynomial and a rescaled Chebyshev polynomial serve as
witnesses for the ATLAS Krylov optimality theorem. All coordinates
below are from the singular decomposition of the original matrix.
-/

noncomputable section
open Matrix Finset Polynomial
open MathlibExt.LinearAlgebra.Matrix.ConjugateGradient
namespace KE01.Baseline

variable {n k m L : ℕ} {A : Mat n} {a b κ ε : ℝ}

/-- The comparison iterate belongs to the indicated Krylov subspace,
including degree zero. -/
theorem compare_mem (H : Mat n) (x : Vec n) (p : ℝ[X])
    (hd : p.natDegree ≤ m) (he : p.eval 0 = 1) :
    x - aeval H p *ᵥ x ∈ krylov H (H *ᵥ x) m := by
  have heq : aeval H p = 1 + ∑ j ∈ range m, p.coeff (j+1) • H^(j+1) := by
    rw [aeval_eq_sum_range' (show p.natDegree < m+1 by omega), sum_range_succ',
      coeff_zero_eq_eval_zero, he, one_smul, pow_zero, add_comm]
  rw [heq, add_mulVec, one_mulVec, sub_add_cancel_left, sum_mulVec]
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro i hi
  rw [smul_mulVec]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨⟨i,mem_range.mp hi⟩, by dsimp only; rw [mulVec_mulVec, pow_succ]⟩

/-- Functional calculus for a known scalar coordinate. -/
private theorem poly_coord (H V : Mat n) (i : Fin n) (t : ℝ)
    (hc : ∀ y, (V *ᵥ (H *ᵥ y)) i = t * (V *ᵥ y) i)
    (p : ℝ[X]) (x : Vec n) :
    (V *ᵥ (aeval H p *ᵥ x)) i = p.eval t * (V *ᵥ x) i := by
  induction p using Polynomial.induction_on with
  | C c => simp [Algebra.algebraMap_eq_smul_one, smul_mulVec, mulVec_smul]
  | add p q hp hq =>
    simp only [map_add, add_mulVec, mulVec_add, Pi.add_apply, hp, hq, eval_add, add_mul]
  | monomial _ p hp =>
    rw [pow_succ', ← mul_assoc, mul_comm (C p) X, mul_assoc, map_mul, aeval_X,
      ← mulVec_mulVec, hc, hp]
    simp only [eval_mul, eval_X, mul_assoc]

/-- A test polynomial bounded at all squared singular values bounds
the physical residual directly in the singular coordinates. -/
theorem poly_residual (p : ℝ[X])
    (hp : ∀ j < n, |p.eval (sv A j ^ 2)| ≤ ε) (x : Vec n) :
    len2 (A *ᵥ (aeval (Aᵀ*A) p *ᵥ x)) ≤ ε^2 * len2 (A *ᵥ x) := by
  obtain ⟨U,V,h⟩ := coord_svd A
  have hcoord (i : Fin n) (y : Vec n) :
      ((V : Mat n) *ᵥ ((Aᵀ*A) *ᵥ y)) i =
        sv A i ^ 2 * ((V : Mat n) *ᵥ y) i := by
    let D := diagonal fun i : Fin n => sv A i
    have hM : (V : Mat n) * (Aᵀ * A) = D * (D * (V : Mat n)) := by
      conv_lhs => rw [h, transpose_mul, transpose_mul, diagonal_transpose]
      change (V : Mat n) * ((V : Mat n)ᵀ * (D * (U : Mat n)ᵀ) *
        ((U : Mat n) * D * (V : Mat n))) = _
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc (V : Mat n), ortho, Matrix.one_mul,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc D, ortho_t,
        Matrix.mul_one, Matrix.mul_assoc]
    rw [mulVec_mulVec y, hM, ← mulVec_mulVec, ← mulVec_mulVec]
    simp only [D, mulVec_diagonal, sq, mul_assoc]
  have he (y : Vec n) :
      len2 (A *ᵥ y) = ∑ i : Fin n, (sv A i * ((V : Mat n) *ᵥ y) i)^2 := by
    conv_lhs => rw [h, ← mulVec_mulVec, ← mulVec_mulVec, orth_len (ortho_t U)]
    simp only [len2_sum, mulVec_diagonal]
  rw [he, he x, Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [poly_coord (Aᵀ*A) (V : Mat n) i _ (hcoord i), mul_left_comm, mul_pow]
  have h' : p.eval (sv A i ^ 2) ^ 2 ≤ ε^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hp i i.isLt) 2
  exact mul_le_mul_of_nonneg_right h' (sq_nonneg _)

private theorem energy_form (A : Mat n) (x : Vec n) :
    energyNorm (Aᵀ*A) x = Real.sqrt (len2 (A *ᵥ x)) := by
  rw [energyNorm, ← mulVec_mulVec, dotProduct_transpose_mulVec]
  rfl

/-- Transfer ATLAS Krylov optimality to the unpreconditioned sparse
normal-equation iteration and an arbitrary witness polynomial. -/
theorem cg_residual (hA : IsUnit A.det) (p : ℝ[X])
    (hd : p.natDegree ≤ m) (he : p.eval 0 = 1)
    (hp : ∀ j < n, |p.eval (sv A j ^ 2)| ≤ ε) (b : Vec n) :
    len2 (A *ᵥ (iterate (Aᵀ*A) (Aᵀ *ᵥ b) 0 m).x - b) ≤ ε^2 * len2 b := by
  let H := Aᵀ*A
  let x := A⁻¹ *ᵥ b
  have hg : H.PosDef := by
    simpa only [H, conjTranspose_eq_transpose_of_trivial] using
      PosDef.conjTranspose_mul_self A
        (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det A).mpr hA))
  have hx : A *ᵥ x = b := by
    rw [show x = A⁻¹ *ᵥ b from rfl, mulVec_mulVec, mul_nonsing_inv A hA, one_mulVec]
  have hx' : H *ᵥ x = Aᵀ *ᵥ b := by rw [show H = Aᵀ*A from rfl, ← mulVec_mulVec, hx]
  have hz := compare_mem H x p hd he
  rw [hx'] at hz
  have hz' : x - aeval H p *ᵥ x ∈ krylov H (Aᵀ *ᵥ b - H *ᵥ 0) m := by simpa
  have hm := energyNorm_iterate_le hg hx' 0 m hz'
  have he' : 0 + (x - aeval H p *ᵥ x) - x = -(aeval H p *ᵥ x) := by abel
  rw [he'] at hm
  unfold H at hm
  rw [energy_form, energy_form, mulVec_sub, hx, mulVec_neg,
    show ∀ y : Vec n, len2 (-y) = len2 y from fun y => by simp [len2]] at hm
  have ht := poly_residual p hp x
  rw [hx] at ht
  exact ((Real.sqrt_le_sqrt_iff (len2_nonneg _)).mp hm).trans ht

/-- A degree-one outlier factor. -/
def kill (t : ℝ) : ℝ[X] := 1 - C t⁻¹ * X

private theorem kill_deg (t : ℝ) : (kill t).natDegree ≤ 1 := by
  apply (natDegree_sub_le _ _).trans
  exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))

private theorem kill_bound (ht : 0 < b) (ha : 0 ≤ a) (hab : a ≤ b) :
    |(kill b).eval a| ≤ 1 := by
  have h : b⁻¹ * a ≤ 1 := (inv_mul_le_iff₀ ht).mpr (by simpa)
  simp only [kill,eval_sub, eval_one, eval_mul, eval_C, eval_X, abs_le]
  constructor <;> linarith only [h, mul_nonneg (inv_pos.mpr ht).le ha]

/-- Append one linear factor per outlier to any polynomial already
small on the tail. Taking k = n also proves finite termination. -/
theorem suppress (hn : 0 < n) (hA : IsUnit A.det) (hε : 0 ≤ ε)
    (hk : k ≤ n) (p : ℝ[X]) (hd : p.natDegree ≤ m) (he : p.eval 0 = 1)
    (ht : ∀ j < n, k ≤ j → |p.eval (sv A j ^ 2)| ≤ ε) :
    ∃ q : ℝ[X], q.natDegree ≤ k+m ∧ q.eval 0 = 1 ∧
      ∀ j < n, |q.eval (sv A j ^ 2)| ≤ ε := by
  induction k generalizing m p with
  | zero => exact ⟨p, by simpa, he, fun j hj => ht j hj (Nat.zero_le _)⟩
  | succ k ih =>
    have hs : 0 < sv A k := (Power.sv_pos hn hA).trans_le
      (sv_mono A (show k ≤ n-1 by omega))
    have hpos : 0 < sv A k ^ 2 := by positivity
    let w := kill (sv A k^2)
    have hd' : (w * p).natDegree ≤ 1 + m :=
      natDegree_mul_le.trans (Nat.add_le_add (kill_deg _) hd)
    rw [Nat.add_assoc]
    apply ih (by omega) (w*p) hd' (by simp [w,kill,he])
    intro j hj hkj
    rw [eval_mul, abs_mul]
    rcases hkj.eq_or_lt with h|h
    · subst j
      simp [w,kill,inv_mul_cancel₀ hpos.ne',hε]
    · have hw : |w.eval (sv A j ^ 2)| ≤ 1 := kill_bound hpos (sq_nonneg _)
        (pow_le_pow_left₀ (sv_nn _ _) (sv_mono A h.le) 2)
      exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans (ht j hj h)

private theorem chebyshev (ha : 0 < a) (hab : a < b) (hL : 1 ≤ L)
    (hm : 200*(L:ℝ)*Real.sqrt (b/a) ≤ m) :
    ∃ p : ℝ[X], p.natDegree ≤ m ∧ p.eval 0 = 1 ∧
      ∀ t, a ≤ t → t ≤ b → |p.eval t| ≤ 1 / 2^(200*L) := by
  let d := Refine.den a b m
  let w : ℝ[X] := C ((b+a)/(b-a)) - C (2/(b-a)) * X
  let p := C d⁻¹ * (Chebyshev.T ℝ (m:ℤ)).comp w
  have hw : w.natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have he (t : ℝ) : p.eval t = d⁻¹ * Refine.value a b m t := by
    have he' : w.eval t = Refine.w a b t := by
      simp only [w, Refine.w, eval_sub, eval_mul, eval_X, eval_C]
      ring
    simp only [p, eval_mul, eval_C, eval_comp, he', Refine.value]
  refine ⟨p,?_,?_,?_⟩
  · refine (natDegree_C_mul_le _ _).trans (natDegree_comp_le.trans ?_)
    rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left _ hw).trans (by simp)
  · rw [he]
    exact inv_mul_cancel₀ (Refine.den_pos ha hab m).ne'
  · intro t hat htb
    rw [he]
    exact Refine.residual_le ha hab hat htb hL hm

/-- This integer bound is used exclusively in the analysis of the
stopping time. It need not be computed or supplied to the iteration. -/
def steps (k : ℕ) (κ ε : ℝ) := k + 400 * Power.budget 1 0 ε * ⌈κ⌉₊

/-- The interval is enlarged to avoid a separate equal-tail branch.
Its square-root condition ratio is exactly twice the supplied bound. -/
theorem steps_residual (hkn : k < n) (hA : IsUnit A.det) (hκ : 1 ≤ κ)
    (ht : sv A k ≤ κ * sv A (n-1)) (he : 0 < ε) (he' : ε < 1/2) (b : Vec n) :
    len2 (A *ᵥ (iterate (Aᵀ*A) (Aᵀ *ᵥ b) 0 (steps k κ ε)).x - b) ≤ ε^2 * len2 b := by
  let L := Power.budget 1 0 ε
  let a := sv A (n-1)^2
  let c := (2*κ)^2 * a
  have hn : 0 < n := by omega
  have ha : 0 < a := by have := Power.sv_pos hn hA; unfold a; positivity
  have hc : a < c := lt_mul_of_one_lt_left ha (by nlinarith)
  have hk : 0 ≤ κ := zero_le_one.trans hκ
  obtain ⟨hl,_,hε,_⟩ := Power.budget_spec (n := 1) zero_lt_one 0 he he'
  have hm : 200*(L:ℝ)*Real.sqrt (c/a) ≤ (↑(400*L*⌈κ⌉₊ : ℕ) : ℝ) := by
    rw [show c/a = (2*κ)^2 from mul_div_cancel_right₀ _ ha.ne',
      Real.sqrt_sq (by positivity)]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (Nat.le_ceil κ) (Nat.cast_nonneg (α := ℝ) L)]
  obtain ⟨p,hd,h0,hp⟩ := chebyshev ha hc hl hm
  have hr (j : ℕ) (hj : j < n) (hkj : k ≤ j) : |p.eval (sv A j ^ 2)| ≤ ε := by
    refine (hp _ (pow_le_pow_left₀ (sv_nn _ _) (sv_mono A (by omega)) 2) ?_).trans hε
    have hw := pow_le_pow_left₀ (sv_nn _ _) ((sv_mono A hkj).trans ht) 2
    rw [mul_pow] at hw
    exact hw.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hk (by linarith) 2) ha.le)
  obtain ⟨q,hq,h1,hs⟩ := suppress hn hA he.le hkn.le p hd h0 hr
  exact cg_residual hA q hq h1 hs b

theorem n_residual (hn : 0 < n) (hA : IsUnit A.det) (he : 0 ≤ ε) (b : Vec n) :
    len2 (A *ᵥ (iterate (Aᵀ*A) (Aᵀ *ᵥ b) 0 n).x - b) ≤ ε^2 * len2 b := by
  obtain ⟨q,hq,h1,hs⟩ := suppress hn hA he le_rfl (1 : ℝ[X])
    (by simp : (1 : ℝ[X]).natDegree ≤ 0) (by simp) (fun j hj hj' => by omega)
  exact cg_residual hA q hq h1 hs b

#print axioms steps_residual
#print axioms n_residual

end KE01.Baseline

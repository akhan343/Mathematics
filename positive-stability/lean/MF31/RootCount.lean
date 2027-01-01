module

public import MF31.RayBound
public import MF31.Spectral
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A strict count of bad eigenvalues for Q²-matrices

Multiplicities are encoded by an arbitrary enumeration of the roots of
the reflected characteristic polynomial. The squared characteristic
polynomial identity uses only determinant multiplicativity.
-/

@[expose] public section
namespace MF31.Angular
open Real Polynomial Matrix
noncomputable section

private theorem two_terms {a c b alpha : ℝ} (hpos : 0 < alpha) (hl : alpha < π)
    (ha : 0 < a) (hc : 0 < c) (hb : |b| = alpha)
    (x : ℝ) :
    ‖(a:ℂ) + c * ray b x‖ < a + c * exp x := by
  have h₀ : (ray b x).im ≠ 0 := by
    have hs : sin b ≠ 0 := by
      have h₁ := sin_pos_of_pos_of_lt_pi
        hpos hl
      rcases le_total 0 b with h|h
      · rw [abs_of_nonneg h] at hb
        rw [hb]
        exact h₁.ne'
      rw [abs_of_nonpos h] at hb
      rw [← neg_neg b, hb,sin_neg]
      exact neg_ne_zero.mpr h₁.ne'
    simpa [ray,Complex.exp_im] using mul_ne_zero (exp_pos x).ne' hs
  have h : ‖(a:ℂ) + c * ray b x‖ < ‖(a:ℂ)‖ + ‖(c:ℂ) * ray b x‖ := by
    apply lt_of_le_of_ne (norm_add_le _ _)
    rw [Ne, Complex.norm_add_eq_iff, Complex.arg_ofReal_of_nonneg ha.le,
      Complex.arg_ofReal_mul hc]
    have hn : ray b x ≠ 0 := Complex.exp_ne_zero _
    simp only [Complex.ofReal_eq_zero, ha.ne', mul_eq_zero, hc.ne', hn, false_or]
    exact fun he => h₀ (Complex.arg_eq_zero_iff.mp he.symm).2
  simpa [norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.le,
    Real.norm_of_nonneg hc.le,norm_ray] using h

theorem peak_at {alpha : ℝ} (hpos : 0 < alpha) (hl : alpha < π)
    {p : ℝ[X]} (h : 0 < p.natDegree)
    (hc : ∀ i, i ≤ p.natDegree → 0 < p.coeff i)
    (b : ℝ) (hb : |b| = alpha) (x : ℝ) :
    ‖aeval (ray b x) p‖ < ‖aeval (ray 0 x) p‖ := by
  have he : ray 0 x = (exp x : ℂ) := by simp [ray]
  have hn : p.natDegree + 1 = 2 + (p.natDegree - 1) := by omega
  have hp : 0 < p.eval (exp x) := by
    rw [eval_eq_sum_range]
    exact Finset.sum_pos (fun i hi => mul_pos
      (hc i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (pow_pos (exp_pos _) i))
        (Finset.nonempty_range_iff.mpr (by omega))
  have hr : aeval (ray 0 x) p = Complex.ofReal (p.eval (exp x)) := by
    rw [he, aeval_eq_sum_range, eval_eq_sum_range]
    simp [Algebra.smul_def]
  rw [hr,Complex.norm_real, Real.norm_of_nonneg hp.le, aeval_eq_sum_range, eval_eq_sum_range,
    hn, Finset.sum_range_add, Finset.sum_range_add]
  apply lt_of_le_of_lt (norm_add_le _ _)
  apply add_lt_add_of_lt_of_le
  · simpa [Finset.sum_range_succ, Algebra.smul_def] using
      two_terms hpos hl (hc 0 (Nat.zero_le _)) (hc 1 h) hb x
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro i hi
  have hh := Finset.mem_range.mp hi
  have hi' : 0 < p.coeff (2+i) := hc _ (by omega)
  simp [Real.norm_of_nonneg hi'.le,norm_pow,norm_ray]

private theorem peak {p : ℝ[X]} (h : 0 < p.natDegree)
    (hc : ∀ i, i ≤ p.natDegree → 0 < p.coeff i)
    (b : ℝ) (hb : |b| = alpha) (x : ℝ) :
    ‖aeval (ray b x) p‖ < ‖aeval (ray 0 x) p‖ :=
  peak_at (by unfold alpha; positivity) (by unfold alpha; linarith [pi_pos]) h hc b hb x

private theorem enumerate (s : Multiset ℂ) (n : ℕ) (h : s.card = n) :
    ∃ z : Fin n → ℂ, ∀ x : ℂ, (s.map (fun y => x - y)).prod = ∏ i, (x - z i) := by
  subst n
  induction s using Multiset.induction_on with
  | empty => rw [Multiset.card_zero]; exact ⟨fun _ => 0, by simp⟩
  | @cons a s ih =>
    obtain ⟨z,hz⟩ := ih
    rw [Multiset.card_cons]
    refine ⟨Fin.cons a z, fun x => ?_⟩
    simp [Fin.prod_univ_succ, hz]

variable {n : ℕ} {ι : Type} [Fintype ι]

theorem matrix_split (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ z : Fin n → ℂ, ∀ x : ℂ, aeval x (-A).charpoly = ∏ i, (x - z i) := by
  let p := (-A).charpoly.map (algebraMap ℝ ℂ)
  have hs := IsAlgClosed.splits p
  have hm : p.Monic := (-A).charpoly_monic.map _
  have hn : p.roots.card = n := by
    rw [← hs.natDegree_eq_card_roots]
    simp [p]
  obtain ⟨z,hz⟩ := enumerate p.roots n hn
  exact ⟨z,fun x => by rw [← eval_map_algebraMap]; exact
    (hs.eval_eq_prod_roots_of_monic hm x).trans (hz x)⟩

private theorem shift_eval (A : Matrix (Fin n) (Fin n) ℝ) (x : ℂ) :
    aeval x (-A).charpoly = (Spectral.shift A x).det := by
  rw [← eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly,
    Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
  change (x • 1 - Complex.ofRealHom.mapMatrix (-A)).det = _
  rw [map_neg, sub_neg_eq_add]
  rfl

theorem square_split (A : Matrix (Fin n) (Fin n) ℝ) (z : ι → ℂ)
    (hz : ∀ x : ℂ, aeval x (-A).charpoly = ∏ i, (x - z i)) (x : ℂ) :
    aeval x (-(A*A)).charpoly = ∏ i, (x - (-(z i)^2)) := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (-x) (show 0 < 2 by decide)
  have he : Spectral.shift A w * Spectral.shift A (-w) = Spectral.shift (A*A) x := by
    unfold Spectral.shift
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_neg,
      ← sq, hw, neg_neg, neg_smul, map_mul]
    abel
  rw [shift_eval, ← he, Matrix.det_mul, ← shift_eval, ← shift_eval, hz, hz,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by linear_combination -hw

theorem matrix_Q_count (A : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n)
    (hp : ∀ i, i ≤ n → 0 < (-A).charpoly.coeff i)
    (hq : ∀ i, i ≤ n → 0 < (-(A*A)).charpoly.coeff i)
    (z : ι → ℂ) (hz : ∀ x : ℂ, aeval x (-A).charpoly = ∏ i, (x - z i)) :
    3 * (Finset.univ.filter (fun i => 0 ≤ (z i).re)).card < 2 * Fintype.card ι := by
  have hnz (i : ι) : z i ≠ 0 := by
    intro h₀
    have he := hz 0
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h₀])] at he
    have hc := hp 0 (Nat.zero_le n)
    rw [← eval_map_algebraMap, ← coeff_zero_eq_eval_zero, coeff_map] at he
    simp [hc.ne'] at he
  apply count_bound z hnz
  · intro b hb x
    rw [← hz, ← hz]
    apply peak _ _ b hb x
    · simpa using hn
    · simpa using hp
  intro b hb x
  rw [← square_split A z hz,← square_split A z hz]
  apply peak _ _ b hb x
  · simpa using hn
  · simpa using hq

/-- A strict bound on the total algebraic multiplicity of eigenvalues of
a P²-matrix in the closed left half-plane, using the reflected roots. -/
theorem matrix_count (A : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n)
    (h : IsP2 A) (z : ι → ℂ) (hz : ∀ x : ℂ, aeval x (-A).charpoly = ∏ i, (x - z i)) :
    3 * (Finset.univ.filter (fun i => 0 ≤ (z i).re)).card < 2 * Fintype.card ι :=
  matrix_Q_count A hn (Spectral.coeff_pos h.1) (Spectral.coeff_pos h.2) z hz

end
end MF31.Angular

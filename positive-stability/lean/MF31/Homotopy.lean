/-
Excerpts from Anders Houlberg, FOWTCert.HurwitzRouth
https://github.com/joangorting/ainders-fowt-rosco-stability-cert/blob/dcc20315ecce6d564c86b578cd337bc444e93bef/lean/FOWTCert/HurwitzRouth.lean
The upstream proof is kept here with only the definitions and lemmas used by MF31.

MIT License

Copyright (c) 2026 Anders Houlberg, Ainders Math Lab, Copenhagen, Denmark

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic


@[expose] public section

open scoped Polynomial
open Polynomial Complex Set Metric Filter

namespace FOWTCert

/-- A real polynomial is Hurwitz stable if it is nonzero and every complex root has Re(z) < 0. -/
def IsHurwitz (p : ℝ[X]) : Prop :=
  p ≠ 0 ∧ ∀ z : ℂ, aeval z p = 0 → z.re < 0

lemma continuousOn_finset_sum_aux {α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {ι : Type*} (s : Finset ι) {S : Set α}
    (f : ι → α → β) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : α => (0 : β)) S)
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma isHurwitz_mul_iff {p q : ℝ[X]} :
    IsHurwitz (p * q) ↔ IsHurwitz p ∧ IsHurwitz q := by
  constructor
  · rintro ⟨hpq, hroots⟩
    have hp : p ≠ 0 := left_ne_zero_of_mul hpq
    have hq : q ≠ 0 := right_ne_zero_of_mul hpq
    refine ⟨⟨hp, fun z hz => hroots z ?_⟩, ⟨hq, fun z hz => hroots z ?_⟩⟩
    · simp [map_mul, hz]
    · simp [map_mul, hz]
  · rintro ⟨⟨hp, hrp⟩, ⟨hq, hrq⟩⟩
    refine ⟨mul_ne_zero hp hq, fun z hz => ?_⟩
    rw [map_mul, mul_eq_zero] at hz
    rcases hz with h | h
    · exact hrp z h
    · exact hrq z h

/-- Auxiliary lemma: uniform Cauchy bound on roots of a bounded-degree family with bounded coeffs. -/
lemma cauchy_root_bound {p : ℝ[X]} {n : ℕ} {cM m : ℝ}
    (hdeg : p.natDegree = n) (hm : 0 < m) (hlc : m ≤ |p.leadingCoeff|)
    (hcoeff : ∀ k < n, |p.coeff k| ≤ cM) (hcM : 0 ≤ cM) :
    ∀ z : ℂ, aeval z p = 0 → ‖z‖ ≤ max 1 (1 + (n : ℝ) * cM / m) := by
  intro z hz
  by_contra hgt
  push Not at hgt
  have h1 : 1 < ‖z‖ := lt_of_le_of_lt (le_max_left _ _) hgt
  have hR : 1 + (n : ℝ) * cM / m < ‖z‖ := lt_of_le_of_lt (le_max_right _ _) hgt
  have hsum : aeval z p = (p.coeff n : ℂ) * z ^ n +
      ∑ k ∈ Finset.range n, (p.coeff k : ℂ) * z ^ k := by
    rw [Polynomial.aeval_eq_sum_range' (n := n + 1) (by omega), Finset.sum_range_succ, add_comm]
    simp [Algebra.smul_def]
  have hlead : m * ‖z‖ ^ n ≤ ‖(p.coeff n : ℂ) * z ^ n‖ := by
    rw [norm_mul, Complex.norm_real, norm_pow, Real.norm_eq_abs]
    have hlc_eq : p.coeff n = p.leadingCoeff := by rw [Polynomial.leadingCoeff, hdeg]
    rw [hlc_eq]
    exact mul_le_mul_of_nonneg_right hlc (pow_nonneg (norm_nonneg z) n)
  have hrest : ‖∑ k ∈ Finset.range n, (p.coeff k : ℂ) * z ^ k‖ ≤
      (n : ℝ) * cM * ‖z‖ ^ (n - 1) := by
    calc ‖∑ k ∈ Finset.range n, (p.coeff k : ℂ) * z ^ k‖
        ≤ ∑ k ∈ Finset.range n, ‖(p.coeff k : ℂ) * z ^ k‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range n, cM * ‖z‖ ^ (n - 1) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [Finset.mem_range] at hk
          rw [norm_mul, Complex.norm_real, norm_pow, Real.norm_eq_abs]
          have hpow : ‖z‖ ^ k ≤ ‖z‖ ^ (n - 1) :=
            pow_le_pow_right₀ (le_of_lt h1) (by omega)
          exact mul_le_mul (hcoeff k hk) hpow (pow_nonneg (norm_nonneg z) k) hcM
      _ = (n : ℝ) * cM * ‖z‖ ^ (n - 1) := by simp [mul_assoc]
  have hstrict : (n : ℝ) * cM * ‖z‖ ^ (n - 1) < m * ‖z‖ ^ n := by
    rcases n with _ | n'
    · simp at *; linarith
    · simp only [Nat.add_sub_cancel]
      have hpow_pos : 0 < ‖z‖ ^ n' := pow_pos (by linarith) n'
      have hlt : (n' + 1 : ℝ) * cM < m * ‖z‖ := by
        have hdiv : ((n' + 1 : ℕ) : ℝ) * cM / m < ‖z‖ := by linarith
        have := (div_lt_iff₀ hm).mp hdiv
        push_cast at this; linarith
      calc ((n' + 1 : ℕ) : ℝ) * cM * ‖z‖ ^ n'
          < (m * ‖z‖) * ‖z‖ ^ n' := by
            push_cast; exact mul_lt_mul_of_pos_right hlt hpow_pos
        _ = m * ‖z‖ ^ (n' + 1) := by rw [pow_succ]; ring
  have hne : aeval z p ≠ 0 := by
    rw [hsum]
    intro hzero
    have heq : (p.coeff n : ℂ) * z ^ n = -(∑ k ∈ Finset.range n, (p.coeff k : ℂ) * z ^ k) :=
      eq_neg_of_add_eq_zero_left hzero
    have hnorm := congrArg norm heq
    rw [norm_neg] at hnorm
    linarith
  exact hne hz

/-- Helper: finite simultaneous continuity on coefficients 0..n (avoids heavy dependent Finset.attach). -/
lemma exists_uniform_coeff_eta {P : ℝ → ℝ[X]} {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) {γ : ℝ} (hγ : 0 < γ) :
    ∀ n : ℕ, (∀ k ≤ n, ContinuousOn (fun t => (P t).coeff k) (Icc 0 1)) →
      ∃ η > 0, ∀ k ≤ n, ∀ t ∈ Icc (0 : ℝ) 1, |t - t₀| < η → |(P t).coeff k - (P t₀).coeff k| < γ
  | 0, hcont => by
      obtain ⟨η, hη, hb⟩ := Metric.continuousOn_iff.mp (hcont 0 (le_refl 0)) t₀ ht₀ γ hγ
      refine ⟨η, hη, fun k hk t ht hd => ?_⟩
      have hk0 : k = 0 := by omega
      subst hk0
      exact by simpa [Real.dist_eq] using hb t ht (by simpa [Real.dist_eq] using hd)
  | n + 1, hcont => by
      obtain ⟨η1, hη1, h1⟩ := exists_uniform_coeff_eta ht₀ hγ n (fun k hk => hcont k (by omega))
      obtain ⟨η2, hη2, hb2⟩ := Metric.continuousOn_iff.mp (hcont (n + 1) (le_refl _)) t₀ ht₀ γ hγ
      refine ⟨min η1 η2, lt_min hη1 hη2, fun k hk t ht hd => ?_⟩
      by_cases hkn : k ≤ n
      · exact h1 k hkn t ht (lt_of_lt_of_le hd (min_le_left _ _))
      · have hkeq : k = n + 1 := by omega
        subst hkeq
        exact by simpa [Real.dist_eq] using hb2 t ht (by simpa [Real.dist_eq] using lt_of_lt_of_le hd (min_le_right _ _))

/-- Zero-Exclusion Homotopy Theorem (proved via the Maximum Modulus Principle):
    If a continuous family P(t) of real polynomials on [0, 1] has no roots on the imaginary axis
    and no RHP roots with norm >= R, then P(0) is Hurwitz iff P(1) is Hurwitz. -/
theorem hurwitz_homotopy {P : ℝ → ℝ[X]} {n : ℕ} {R : ℝ}
    (_hR : 0 < R)
    (hdeg : ∀ t ∈ Icc (0 : ℝ) 1, (P t).natDegree ≤ n)
    (hcont : ∀ k ≤ n, ContinuousOn (fun t => (P t).coeff k) (Icc 0 1))
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, 0 ≤ z.re → R ≤ ‖z‖ → aeval z (P t) ≠ 0)
    (himag : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ω : ℝ, aeval (Complex.I * ω) (P t) ≠ 0) :
    IsHurwitz (P 0) ↔ IsHurwitz (P 1) := by
  have hP_ne0 : ∀ t ∈ Icc (0 : ℝ) 1, P t ≠ 0 := by
    intro t ht h0
    have := himag t ht 0
    rw [h0] at this
    simp at this
  have hEval_eq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℂ,
      aeval z (P t) = ∑ k ∈ Finset.range (n + 1), ((P t).coeff k : ℂ) * z ^ k := by
    intro t ht z
    rw [Polynomial.aeval_eq_sum_range' (n := n + 1) (Nat.lt_succ_of_le (hdeg t ht))]
    simp [Algebra.smul_def]
  have hF_cont : ContinuousOn (fun p : ℝ × ℂ => aeval p.2 (P p.1)) (Icc (0 : ℝ) 1 ×ˢ univ) := by
    have hsum_cont : ContinuousOn
        (fun p : ℝ × ℂ => ∑ k ∈ Finset.range (n + 1), ((P p.1).coeff k : ℂ) * p.2 ^ k)
        (Icc (0 : ℝ) 1 ×ˢ univ) := by
      refine continuousOn_finset_sum_aux (Finset.range (n + 1)) _ (fun k hk => ?_)
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hc1 : ContinuousOn (fun p : ℝ × ℂ => ((P p.1).coeff k : ℂ)) (Icc (0 : ℝ) 1 ×ˢ univ) :=
        Complex.continuous_ofReal.comp_continuousOn ((hcont k hkn).comp continuousOn_fst (fun p hp => hp.1))
      have hc2 : ContinuousOn (fun p : ℝ × ℂ => p.2 ^ k) (Icc (0 : ℝ) 1 ×ˢ univ) :=
        (continuous_pow k).comp_continuousOn continuousOn_snd
      exact hc1.mul hc2
    exact hsum_cont.congr (fun p hp => hEval_eq p.1 hp.1 p.2)
  let K : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ ‖z‖ ≤ R}
  have hK_compact : IsCompact K := by
    have hK_eq : K = closedBall (0 : ℂ) R ∩ {z : ℂ | 0 ≤ z.re} := by
      ext z; simp [K, mem_closedBall, dist_zero_right, and_comm]
    rw [hK_eq]
    exact (isCompact_closedBall (0 : ℂ) R).inter_right (isClosed_le continuous_const Complex.continuous_re)
  let A : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | ∃ z ∈ K, aeval z (P t) = 0}
  have hA_iff : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ A ↔ IsHurwitz (P t) := by
    intro t ht
    constructor
    · intro hnotA
      refine ⟨hP_ne0 t ht, fun z hz => ?_⟩
      by_contra hge
      push Not at hge
      have hlt : ‖z‖ < R := by
        by_contra hRle; push Not at hRle
        exact hbound t ht z hge hRle hz
      exact hnotA ⟨ht, z, ⟨hge, le_of_lt hlt⟩, hz⟩
    · rintro ⟨_, hhur⟩ ⟨_, z, hzK, hz0⟩
      exact not_lt_of_ge hzK.1 (hhur z hz0)
  have hA_closed : IsClosed A := by
    let Z : Set (ℝ × ℂ) := (Icc (0 : ℝ) 1 ×ˢ K) ∩ (fun p : ℝ × ℂ => aeval p.2 (P p.1)) ⁻¹' {(0 : ℂ)}
    have hZ_closed : IsClosed Z := by
      have h1 : IsClosed (Icc (0 : ℝ) 1 ×ˢ K) := isClosed_Icc.prod hK_compact.isClosed
      have hF' : ContinuousOn (fun p : ℝ × ℂ => aeval p.2 (P p.1)) (Icc (0 : ℝ) 1 ×ˢ K) :=
        hF_cont.mono (Set.prod_mono Subset.rfl (subset_univ K))
      exact hF'.preimage_isClosed_of_isClosed h1 isClosed_singleton
    have hZ_compact : IsCompact Z :=
      (isCompact_Icc.prod hK_compact).of_isClosed_subset hZ_closed (fun _ hp => hp.1)
    have hproj : Prod.fst '' Z = A := by
      ext t
      simp only [mem_image, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_prod, Prod.exists, Z, A]
      constructor
      · rintro ⟨t', z, ⟨⟨ht', hzK⟩, hz0⟩, rfl⟩
        exact ⟨ht', z, hzK, hz0⟩
      · rintro ⟨ht, z, hzK, hz0⟩
        exact ⟨t, z, ⟨⟨ht, hzK⟩, hz0⟩, rfl⟩
    rw [← hproj]
    exact (hZ_compact.image continuous_fst).isClosed
  have hA_open_in : ∀ t₀ ∈ A, ∃ η > 0, ∀ t ∈ Icc (0 : ℝ) 1, |t - t₀| < η → t ∈ A := by
    intro t₀ ⟨ht₀, z₀, hz₀K, hz₀⟩
    have hz₀_re : 0 < z₀.re := by
      rcases lt_or_eq_of_le hz₀K.1 with h | h
      · exact h
      · exfalso
        have hz_eq : z₀ = Complex.I * (z₀.im : ℂ) := by
          apply Complex.ext <;> simp [h.symm]
        rw [hz_eq] at hz₀
        exact himag t₀ ht₀ z₀.im hz₀
    have hz₀_norm : ‖z₀‖ < R := by
      rcases lt_or_eq_of_le hz₀K.2 with h | h
      · exact h
      · exfalso; exact hbound t₀ ht₀ z₀ hz₀K.1 (le_of_eq h.symm) hz₀
    have hP0_map_ne : (P t₀).map (algebraMap ℝ ℂ) ≠ 0 := by
      intro h0
      exact hP_ne0 t₀ ht₀ ((Polynomial.map_eq_zero_iff Complex.ofReal_injective).mp h0)
    let roots0 : Finset ℂ := ((P t₀).map (algebraMap ℝ ℂ)).roots.toFinset.erase z₀
    have hex_eps : ∃ ε > 0, ε < z₀.re ∧ ε < R - ‖z₀‖ ∧
        ∀ w ∈ sphere z₀ ε, aeval w (P t₀) ≠ 0 := by
      let dmin : ℝ := if h : roots0.Nonempty then
          (roots0.image (fun r => ‖r - z₀‖)).min' (h.image _)
        else 1
      have hdmin_pos : 0 < dmin := by
        dsimp only [dmin]
        split_ifs with h
        · rw [Finset.lt_min'_iff]
          intro d hd
          rcases Finset.mem_image.mp hd with ⟨r, hr, rfl⟩
          have hr_ne : r ≠ z₀ := (Finset.mem_erase.mp hr).1
          exact norm_pos_iff.mpr (sub_ne_zero.mpr hr_ne)
        · exact one_pos
      refine ⟨min (min (z₀.re / 2) ((R - ‖z₀‖) / 2)) (dmin / 2), ?_, ?_, ?_, ?_⟩
      · exact lt_min (lt_min (half_pos hz₀_re) (half_pos (sub_pos.mpr hz₀_norm))) (half_pos hdmin_pos)
      · exact lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hz₀_re))
      · exact lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self (sub_pos.mpr hz₀_norm)))
      · intro w hw hroot
        have hmem_roots : w ∈ ((P t₀).map (algebraMap ℝ ℂ)).roots := by
          rw [Polynomial.mem_roots hP0_map_ne, Polynomial.IsRoot]
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hroot
          exact hroot
        have hw_dist : ‖w - z₀‖ = min (min (z₀.re / 2) ((R - ‖z₀‖) / 2)) (dmin / 2) := by
          simpa [mem_sphere, dist_eq_norm] using hw
        have hw_ne : w ≠ z₀ := by
          intro heq; rw [heq, sub_self, norm_zero] at hw_dist
          have hpos : 0 < min (min (z₀.re / 2) ((R - ‖z₀‖) / 2)) (dmin / 2) :=
            lt_min (lt_min (half_pos hz₀_re) (half_pos (sub_pos.mpr hz₀_norm))) (half_pos hdmin_pos)
          linarith
        have hw_in : w ∈ roots0 := Finset.mem_erase.mpr ⟨hw_ne, Multiset.mem_toFinset.mpr hmem_roots⟩
        have hne_r : roots0.Nonempty := ⟨w, hw_in⟩
        have hle_dmin : dmin ≤ ‖w - z₀‖ := by
          dsimp only [dmin]
          simp only [hne_r, ↓reduceDIte]
          exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hw_in)
        have hlt_dmin : ‖w - z₀‖ ≤ dmin / 2 := by rw [hw_dist]; exact min_le_right _ _
        linarith
    obtain ⟨ε, hε_pos, hε_re, hε_R, hε_sphere⟩ := hex_eps
    have hball_sub_K : closedBall z₀ ε ⊆ K := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw
      constructor
      · have h1 : |w.re - z₀.re| ≤ ‖w - z₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z₀)
        have h2 := neg_abs_le (w.re - z₀.re)
        linarith
      · have h1 : ‖w‖ ≤ ‖z₀‖ + ‖w - z₀‖ := by
          calc ‖w‖ = ‖z₀ + (w - z₀)‖ := by ring_nf
            _ ≤ ‖z₀‖ + ‖w - z₀‖ := norm_add_le _ _
        linarith
    have hsphere_ne : (sphere z₀ ε).Nonempty := ⟨z₀ + ε, by simp [abs_of_pos hε_pos]⟩
    have hcont_w : ContinuousOn (fun w : ℂ => ‖aeval w (P t₀)‖) (sphere z₀ ε) := by
      have h1 : (fun w : ℂ => ‖aeval w (P t₀)‖) = (fun w : ℂ => ‖((P t₀).map (algebraMap ℝ ℂ)).eval w‖) := by
        ext w; rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      rw [h1]
      exact (continuous_norm.comp ((P t₀).map (algebraMap ℝ ℂ)).continuous).continuousOn
    obtain ⟨w_min, hw_min_mem, hw_min_le⟩ := (isCompact_sphere z₀ ε).exists_isMinOn hsphere_ne hcont_w
    let δ : ℝ := ‖aeval w_min (P t₀)‖
    have hδ_pos : 0 < δ := norm_pos_iff.mpr (hε_sphere w_min hw_min_mem)
    have hB_max : ∃ M : ℝ, 0 < M ∧ ∀ w ∈ closedBall z₀ ε, ∀ k ≤ n, ‖w ^ k‖ ≤ M := by
      let Bw : ℝ := max 1 (‖z₀‖ + ε)
      refine ⟨Bw ^ n, pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) n, fun w hw k hk => ?_⟩
      rw [mem_closedBall, dist_eq_norm] at hw
      have hw_le : ‖w‖ ≤ Bw := by
        calc ‖w‖ = ‖z₀ + (w - z₀)‖ := by ring_nf
          _ ≤ ‖z₀‖ + ‖w - z₀‖ := norm_add_le _ _
          _ ≤ ‖z₀‖ + ε := by linarith
          _ ≤ Bw := le_max_right _ _
      rw [norm_pow]
      calc ‖w‖ ^ k ≤ Bw ^ k := pow_le_pow_left₀ (norm_nonneg w) hw_le k
        _ ≤ Bw ^ n := pow_le_pow_right₀ (le_max_left _ _) hk
    obtain ⟨M, hM_pos, hM_bound⟩ := hB_max
    have hγ_pos : 0 < δ / (2 * ((n + 1 : ℕ) : ℝ) * M) := by positivity
    obtain ⟨η, hη_gt0, hη_spec⟩ := exists_uniform_coeff_eta ht₀ hγ_pos n hcont
    refine ⟨η, hη_gt0, fun t ht htdist => ?_⟩
    have hdiff_lt : ∀ w ∈ closedBall z₀ ε, ‖aeval w (P t) - aeval w (P t₀)‖ < δ / 2 := by
      intro w hw
      rw [hEval_eq t ht w, hEval_eq t₀ ht₀ w, ← Finset.sum_sub_distrib]
      calc ‖∑ k ∈ Finset.range (n + 1), (((P t).coeff k : ℂ) * w ^ k - ((P t₀).coeff k : ℂ) * w ^ k)‖
          ≤ ∑ k ∈ Finset.range (n + 1), ‖((P t).coeff k : ℂ) * w ^ k - ((P t₀).coeff k : ℂ) * w ^ k‖ :=
            norm_sum_le _ _
        _ < ∑ _k ∈ Finset.range (n + 1), (δ / (2 * ((n + 1 : ℕ) : ℝ))) := by
            apply Finset.sum_lt_sum_of_nonempty (⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩)
            intro k hk
            have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hck := hη_spec k hkn t ht htdist
            have hfact : ((P t).coeff k : ℂ) * w ^ k - ((P t₀).coeff k : ℂ) * w ^ k =
                ((((P t).coeff k - (P t₀).coeff k : ℝ) : ℂ)) * w ^ k := by push_cast; ring
            rw [hfact, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            calc |(P t).coeff k - (P t₀).coeff k| * ‖w ^ k‖
                ≤ |(P t).coeff k - (P t₀).coeff k| * M :=
                  mul_le_mul_of_nonneg_left (hM_bound w hw k hkn) (abs_nonneg _)
              _ < (δ / (2 * ((n + 1 : ℕ) : ℝ) * M)) * M :=
                  mul_lt_mul_of_pos_right hck hM_pos
              _ = δ / (2 * ((n + 1 : ℕ) : ℝ)) := by field_simp
        _ = δ / 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp
    by_contra hnotA
    have hno_root : ∀ w ∈ closedBall z₀ ε, aeval w (P t) ≠ 0 := by
      intro w hw h0
      exact hnotA ⟨ht, w, hball_sub_K hw, h0⟩
    have hdiff_on : DiffContOnCl ℂ (fun w : ℂ => (aeval w (P t))⁻¹) (ball z₀ ε) := by
      have hpoly_diff : DifferentiableOn ℂ (fun w : ℂ => aeval w (P t)) (closedBall z₀ ε) := by
        have h1 : (fun w : ℂ => aeval w (P t)) = (fun w : ℂ => ((P t).map (algebraMap ℝ ℂ)).eval w) := by
          ext w; rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        rw [h1]
        exact ((P t).map (algebraMap ℝ ℂ)).differentiable.differentiableOn
      have hinv_diff : DifferentiableOn ℂ (fun w : ℂ => (aeval w (P t))⁻¹) (closedBall z₀ ε) :=
        hpoly_diff.inv hno_root
      refine ⟨hinv_diff.mono ball_subset_closedBall, ?_⟩
      rw [closure_ball z₀ (ne_of_gt hε_pos)]
      exact hinv_diff.continuousOn
    have hfront : ∀ w ∈ frontier (ball z₀ ε), ‖(aeval w (P t))⁻¹‖ ≤ (δ / 2)⁻¹ := by
      intro w hw
      rw [frontier_ball z₀ (ne_of_gt hε_pos)] at hw
      have h1 : δ ≤ ‖aeval w (P t₀)‖ := hw_min_le hw
      have h2 : ‖aeval w (P t) - aeval w (P t₀)‖ < δ / 2 := hdiff_lt w (sphere_subset_closedBall hw)
      have h3 : δ / 2 < ‖aeval w (P t)‖ := by
        have htri : ‖aeval w (P t₀)‖ ≤ ‖aeval w (P t)‖ + ‖aeval w (P t) - aeval w (P t₀)‖ := by
          calc ‖aeval w (P t₀)‖ = ‖aeval w (P t) - (aeval w (P t) - aeval w (P t₀))‖ := by ring_nf
            _ ≤ ‖aeval w (P t)‖ + ‖aeval w (P t) - aeval w (P t₀)‖ := norm_sub_le _ _
        linarith
      rw [norm_inv]
      exact (inv_le_inv₀ (by linarith) (half_pos hδ_pos)).mpr (le_of_lt h3)
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_ball (x := z₀) (r := ε)) hdiff_on hfront (subset_closure (mem_ball_self hε_pos))
    have hcenter : ‖aeval z₀ (P t)‖ < δ / 2 := by
      have := hdiff_lt z₀ (mem_closedBall_self (le_of_lt hε_pos))
      rw [hz₀, sub_zero] at this
      exact this
    have hcenter_pos : 0 < ‖aeval z₀ (P t)‖ := norm_pos_iff.mpr (hno_root z₀ (mem_closedBall_self (le_of_lt hε_pos)))
    rw [norm_inv] at hmax
    have hge : δ / 2 ≤ ‖aeval z₀ (P t)‖ := (inv_le_inv₀ hcenter_pos (half_pos hδ_pos)).mp hmax
    linarith
  have hIcc_conn : IsConnected (Icc (0 : ℝ) 1) := isConnected_Icc zero_le_one
  have hclopen : A = ∅ ∨ A = Icc (0 : ℝ) 1 := by
    by_contra hneither
    push Not at hneither
    rcases hneither with ⟨hAne, hAnotall⟩
    have hBne : (Icc (0 : ℝ) 1 \ A).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      exact hAnotall (Set.Subset.antisymm (fun t ht => ht.1) hempty)
    let U : Set ℝ := ⋃ (t₀ : A), ball (t₀ : ℝ) (Classical.choose (hA_open_in t₀ t₀.2))
    have hU_open : IsOpen U := isOpen_iUnion (fun _ => isOpen_ball)
    have hA_sub_U : A ⊆ U := fun t ht =>
      Set.mem_iUnion.mpr ⟨⟨t, ht⟩, mem_ball_self (Classical.choose_spec (hA_open_in t ht)).1⟩
    have hU_inter : Icc (0 : ℝ) 1 ∩ U ⊆ A := by
      rintro t ⟨ht, htU⟩
      rcases Set.mem_iUnion.mp htU with ⟨⟨t₀, ht₀⟩, hball⟩
      have hspec := Classical.choose_spec (hA_open_in t₀ ht₀)
      exact hspec.2 t ht (by simpa [mem_ball, Real.dist_eq] using hball)
    have hV_open : IsOpen Aᶜ := hA_closed.isOpen_compl
    have hcover : Icc (0 : ℝ) 1 ⊆ U ∪ Aᶜ := fun t _ =>
      by classical exact if htA : t ∈ A then Or.inl (hA_sub_U htA) else Or.inr htA
    have hdisj : (Icc (0 : ℝ) 1 ∩ (U ∩ Aᶜ)).Nonempty := by
      have h1 : (Icc (0 : ℝ) 1 ∩ U).Nonempty := by
        obtain ⟨t, ht⟩ := hAne
        exact ⟨t, ht.1, hA_sub_U ht⟩
      have h2 : (Icc (0 : ℝ) 1 ∩ Aᶜ).Nonempty := by
        obtain ⟨t, ht⟩ := hBne
        exact ⟨t, ht.1, ht.2⟩
      exact hIcc_conn.isPreconnected U Aᶜ hU_open hV_open hcover h1 h2
    obtain ⟨t, htIcc, htU, htnotA⟩ := hdisj
    exact htnotA (hU_inter ⟨htIcc, htU⟩)
  rw [← hA_iff 0 (left_mem_Icc.mpr zero_le_one), ← hA_iff 1 (right_mem_Icc.mpr zero_le_one)]
  rcases hclopen with hE | hAll
  · simp [hE]
  · simp [hAll]

end FOWTCert

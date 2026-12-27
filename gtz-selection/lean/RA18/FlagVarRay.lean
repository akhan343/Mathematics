module
public import RA18.FlagVarStable
@[expose] public section

/-! Rayleigh inequalities for fixed-cardinality determinantal sampling,
derived from the generating polynomial without a solver or imported
probabilistic result. -/
noncomputable section
open Matrix Finset Complex
namespace RA18.Volume.FlagVar
variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def tiltPair (i j : ι) (w : ℂ) (t : ι) :=
  (if i = t then 1+I else 1) * (if j = t then w else 1)

omit [Fintype ι] in
private theorem pair_zero (B : Finset (Finset ι)) (m : Finset ι → ℝ)
    (k : ℕ) (hk : ∀ S ∈ B, S.card = k) (h : Stable B m) (i j : ι)
    (hij : i ≠ j) (w : ℂ) (hw : 0 < w.im) :
    ∑ S ∈ B, (m S:ℂ) * ∏ t ∈ S, tiltPair i j w t ≠ 0 := by
  let ε := w.im / (1 + |w.re|)
  let c : ℂ := ⟨1,ε⟩
  have hp : 0 < ε := div_pos hw (by positivity)
  have he : ε * (1 + |w.re|) = w.im := div_mul_cancel₀ _ (by positivity)
  have hc : 0 < (c*w).im := by
    rw [mul_im]
    change 0 < 1 * w.im + ε * w.re
    linarith only [he,hp,mul_le_mul_of_nonneg_left (neg_le_abs w.re) hp.le]
  have ht (t : ι) : Upper (c * tiltPair i j w t) := by
    by_cases hi : i = t
    · subst t
      simp [tiltPair,Ne.symm hij,Upper,c]
      linarith
    by_cases hj : j = t
    · simpa [tiltPair,hi,hj,Upper] using hc
    simpa [tiltPair,hi,hj,Upper,c] using hp
  have hh := h _ ht
  intro hz
  apply hh
  calc
    _ = c^k * ∑ S ∈ B, (m S:ℂ) * ∏ t ∈ S, tiltPair i j w t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.prod_mul_distrib,prod_const,hk S hS]
      ring
    _ = 0 := by rw [hz,mul_zero]

def oneMass (B : Finset (Finset ι)) (m : Finset ι → ℝ) (i : ι) :=
  ∑ S ∈ B with i ∈ S, m S

def twoMass (B : Finset (Finset ι)) (m : Finset ι → ℝ) (i j : ι) :=
  ∑ S ∈ B with i ∈ S ∧ j ∈ S, m S

omit [Fintype ι] in
private theorem pair_expand (B : Finset (Finset ι)) (m : Finset ι → ℝ)
    (i j : ι) (w : ℂ) :
    (∑ S ∈ B, (m S:ℂ) * ∏ t ∈ S, tiltPair i j w t) =
    ((∑ S ∈ B, m S : ℝ):ℂ) + I * (oneMass B m i : ℂ) +
      (w-1) * ((oneMass B m j : ℂ) + I * (twoMass B m i j : ℂ)) := by
  simp only [oneMass,twoMass,sum_filter,ofReal_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  simp only [tiltPair,Finset.prod_mul_distrib,Finset.prod_ite_eq]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi,hj] <;> ring

private theorem ratio_zero {a b c d : ℝ} (h : b*c < a*d) :
    ∃ w : ℂ, 0 < w.im ∧
      (a:ℂ)+I*(b:ℂ)+(w-1)*((c:ℂ)+I*(d:ℂ))=0 := by
  let A : ℂ := a + I*b
  let B : ℂ := c + I*d
  have hb : B ≠ 0 := by
    intro hz
    have hc : c = 0 := by simpa [B] using congrArg Complex.re hz
    have hd : d = 0 := by simpa [B] using congrArg Complex.im hz
    rw [hc,hd,mul_zero,mul_zero] at h
    exact lt_irrefl _ h
  refine ⟨1-A/B,?_,?_⟩
  · rw [sub_im,one_im,div_im,← sub_div]
    have hn : A.im * B.re - A.re * B.im < 0 := by simpa [A,B] using sub_neg.mpr h
    exact sub_pos.mpr (div_neg_of_neg_of_pos hn (normSq_pos.mpr hb))
  change A+(1-A/B-1)*B=0
  rw [sub_right_comm,sub_self,zero_sub,neg_mul,div_mul_cancel₀ _ hb,add_neg_cancel]

omit [Fintype ι] in
theorem negative_correlation (B : Finset (Finset ι)) (m : Finset ι → ℝ)
    (k : ℕ) (hk : ∀ S ∈ B, S.card = k) (hs : Stable B m)
    (i j : ι) (hij : i ≠ j) :
    (∑ S ∈ B, m S) * twoMass B m i j ≤ oneMass B m i * oneMass B m j := by
  by_contra! h
  obtain ⟨w,hw,hz⟩ := ratio_zero h
  exact pair_zero B m k hk hs i j hij w hw ((pair_expand B m i j w).trans hz)

/-- Negative correlation of any two distinct inclusion events. -/
theorem gram_pair {k r : ℕ} (A : Frame ι r)
    (hfull : ∃ S ∈ powersetCard r univ, 0 < (rowGram A S).det)
    (hk : k ≤ r) (i j : ι) (hij : i ≠ j) :
    let B := powersetCard k (univ : Finset ι)
    let m := fun S => (rowGram A S).det
    (∑ S ∈ B, m S) * twoMass B m i j ≤ oneMass B m i * oneMass B m j :=
  negative_correlation _ _ k (fun _ hS => (mem_powersetCard.mp hS).2)
    (gram_stable A hfull hk) i j hij

#print axioms gram_pair
end RA18.Volume.FlagVar

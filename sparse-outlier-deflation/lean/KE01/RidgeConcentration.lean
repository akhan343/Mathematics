import KE01.BernoulliTrace

/-! # Ridge sampling with independent Bernoulli selectors

The factorization in the proof only whitens the sum for analysis.
The sampled matrix is exactly a diagonal scaling with dropped rows set to zero. -/

noncomputable section
open Matrix Finset
namespace KE01.TracePower

variable {m n : ℕ} {u : ℝ}

private theorem square_gram {G : Mat n} (hg : G.PosDef) :
    ∃ T : Mat n, G = Tᵀ * T ∧ IsUnit T.det := by
  let e := hg.isHermitian.eigenvalues
  let V : Mat n := hg.isHermitian.eigenvectorUnitary
  let D := diagonal (fun i => Real.sqrt (e i))
  let T := D * Vᵀ
  have hd : Dᵀ = D := by simp [D]
  have hsq : D * D = diagonal e := by
    unfold D
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hg.eigenvalues_pos i).le
  have he : G = Tᵀ * T := by
    unfold T
    rw [transpose_mul, transpose_transpose, hd, Matrix.mul_assoc, ← Matrix.mul_assoc D, hsq]
    simpa [Unitary.conjStarAlgAut_apply, star, conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_assoc] using hg.isHermitian.spectral_theorem
  have hunit : IsUnit G.det := (isUnit_iff_isUnit_det _).mp hg.isUnit
  rw [he, det_mul, det_transpose, isUnit_iff_ne_zero] at hunit
  refine ⟨T,he,isUnit_iff_ne_zero.mpr ?_⟩
  intro h
  exact hunit (by rw [h, zero_mul])

private theorem whiten (X : Stack.Rect m n) (hu : 0 < u) :
    ∃ (T : Mat n) (w : Fin m → Vec n),
      Contract w ∧ (∀ i, len2 (w i) = Stack.score X u i) ∧
      (∀ x, len2 (T *ᵥ x) = Stack.ridge X u x) ∧
      (∀ i x, w i ⬝ᵥ (T *ᵥ x) = (X *ᵥ x) i) := by
  let G := Xᵀ * X + u • (1 : Mat n)
  have hpos : G.PosDef := by
    have h : (Xᵀ * X).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X
    unfold G
    rw [add_comm]
    exact (PosDef.one.smul hu).add_posSemidef h
  obtain ⟨T, he, ht⟩ := square_gram hpos
  let w := fun i => (T⁻¹)ᵀ *ᵥ X i
  have hlen (x : Vec n) : len2 (T *ᵥ x) = Stack.ridge X u x := by
    calc
      _ = x ⬝ᵥ ((Tᵀ * T) *ᵥ x) := by rw [← mulVec_mulVec, dotProduct_transpose_mulVec]; rfl
      _ = _ := by
        rw [← he]
        unfold G
        rw [add_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
          dotProduct_transpose_mulVec, dotProduct_smul]; rfl
  have hj (i) (x : Vec n) : w i ⬝ᵥ (T *ᵥ x) = (X *ᵥ x) i := by
    unfold w
    rw [dotProduct_comm, dotProduct_transpose_mulVec, mulVec_mulVec, nonsing_inv_mul _ ht,
      one_mulVec]
    rfl
  refine ⟨T,w,?_,?_,hlen,hj⟩
  · intro y
    let x := T⁻¹ *ᵥ y
    have hy : y = T *ᵥ x := by unfold x; rw [mulVec_mulVec, mul_nonsing_inv _ ht, one_mulVec]
    rw [hy, hlen]
    simp only [hj]
    unfold Stack.ridge
    rw [len2_sum]
    exact le_add_of_nonneg_right (mul_nonneg hu.le (len2_nonneg x))
  · intro i
    change len2 (w i) = X i ⬝ᵥ (G⁻¹ *ᵥ X i)
    rw [he, Matrix.mul_inv_rev, ← transpose_nonsing_inv, ← mulVec_mulVec]
    unfold len2 w
    rw [dotProduct_transpose_mulVec]

namespace Rates

variable (r : Rates m) (X : Stack.Rect m n)

def sample (z : Bits m) := diagonal (fun i => Real.sqrt (r.wt z i)) * X

private theorem wt_nn (z : Bits m) (i : Fin m) : 0 ≤ r.wt z i := by
  unfold wt
  split
  · exact inv_nonneg.mpr (r.pos i).le
  · exact le_rfl

private theorem error_eval (w : Fin m → Vec n) (z : Bits m) (x : Vec n) :
    x ⬝ᵥ (r.err w z *ᵥ x) = ∑ i, (r.wt z i - 1) * (w i ⬝ᵥ x)^2 := by
  unfold err
  rw [sum_mulVec, dotProduct_sum]
  apply sum_congr rfl
  intro i _
  have he : vecMulVec (w i) (w i) *ᵥ x = (w i ⬝ᵥ x) • w i := by
    rw [vecMulVec_mulVec]
    ext j
    exact mul_comm _ _
  rw [smul_mulVec, he, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm x, sq]

private theorem sample_error {T : Mat n} {w : Fin m → Vec n}
    (hj : ∀ i x, w i ⬝ᵥ (T *ᵥ x) = (X *ᵥ x) i)
    (z : Bits m) (x : Vec n) :
    Stack.ridge (r.sample X z) u x - Stack.ridge X u x =
    (T *ᵥ x) ⬝ᵥ (r.err w z *ᵥ T *ᵥ x) := by
  rw [error_eval, Stack.ridge, Stack.ridge, add_sub_add_right_eq_sub,
      sample, ← mulVec_mulVec, len2_sum, len2_sum, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i _
  rw [mulVec_diagonal, mul_pow, Real.sq_sqrt (r.wt_nn z i), hj]
  ring

/-- A trace-moment version of matrix concentration for the actual ridge
sampling law. Rates of one are unrestricted. Zero rows may be padded. -/
theorem sampling (hu : 0 < u) {a : ℝ} (ha : 0 ≤ a)
    (hsmall : ∀ i, r.p i < 1 → Stack.score X u i ≤ a * r.p i)
    {D : ℕ} (hd : 0 < D) (hD : 4 * D * a ≤ 1) :
    ∃ bad : Finset (Bits m),
      (∑ z ∈ bad, r.law.mass z) ≤ (48 * D * a)^D * n ∧
      ∀ z ∉ bad, Stack.Approx X (r.sample X z) u := by
  obtain ⟨T,w,hw,hn,ht,hj⟩ := whiten X hu
  have hs (i : Fin m) (hi : r.p i < 1) : (r.p i)⁻¹ * len2 (w i) ≤ a := by
    rw [hn, inv_mul_eq_div, div_le_iff₀ (r.pos i)]
    exact hsmall i hi
  refine ⟨_,r.tail w hw ha hs hD,?_⟩
  intro z hz x
  simp only [mem_filter, mem_univ, true_and, not_lt] at hz
  have hx := control (r.symm w z) hd hz (T *ᵥ x)
  rw [← r.sample_error X hj z x (u := u), ht] at hx
  rw [abs_le] at hx
  constructor <;> linarith

private theorem small_tail {L : ℕ} (hL : 10 ≤ L) (hn : n ≤ 2^L) :
    (48 * ((10 * L:ℕ):ℝ) * (1/(1000*L)))^(10*L) * n ≤
      1/(10^8 * (L:ℝ)^6) := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have h1 : 48 * ((10 * L:ℕ):ℝ) * (1/(1000*L)) ≤ 1/2 := by
    push_cast
    field_simp
    linarith
  have hl : (L:ℝ) ≤ 2^L := by
    exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
  have hq : (10:ℝ)^8 ≤ 2^(3*L) := by
    refine le_trans (b := (2:ℝ)^30) (by norm_num) ?_
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ (1/2:ℝ)^(10*L) * 2^L :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) h1 _) (by exact_mod_cast hn)
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity)]
      refine le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul hq (pow_le_pow_left₀ hp.le hl 6) (by positivity) (by positivity))
        (by positivity)) ?_
      rw [one_div, inv_pow, ← pow_mul, ← pow_add, mul_assoc, ← pow_add,
        show L + (3*L+L*6) = 10*L by omega, inv_mul_cancel₀ (by positivity)]

/-- Concrete failure allowance for h = 1000 L and independent row sampling. -/
theorem ridge_sampling (hu : 0 < u) {L : ℕ} (hL : 10 ≤ L) (hn : n ≤ 2^L)
    (hscore : ∀ i, min 1 (1000 * L * Stack.score X u i) ≤ r.p i) :
    ∃ bad : Finset (Bits m),
      (∑ z ∈ bad, r.law.mass z) ≤ 1/(10^8 * (L:ℝ)^6) ∧
      ∀ z ∉ bad, Stack.Approx X (r.sample X z) u := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hsmall (i : Fin m) (h : r.p i < 1) :
      Stack.score X u i ≤ 1/(1000*L) * r.p i := by
    have hi := (min_le_iff.mp (hscore i)).resolve_left (not_le.mpr h)
    field_simp
    linarith
  have hd : 0 < 10*L := by omega
  have hv : 4 * ((10*L:ℕ):ℝ) * (1/(1000*L)) ≤ 1 := by
    push_cast
    field_simp
    linarith
  obtain ⟨bad, hbad, hok⟩ := r.sampling X hu (by positivity) hsmall hd hv
  exact ⟨bad, hbad.trans (small_tail hL hn), hok⟩


/-- Marginals for the same probability law as the spectral event. -/
theorem marginal (i : Fin m) : r.law.avg (fun z => Stack.bit (z i)) = r.p i := by
  let f : Fin m → Bool → ℝ := fun j b =>
    r.prob j b * (if j = i then Stack.bit b else 1)
  have h₁ (z : Bits m) : ∏ j, f j (z j) = r.law.mass z * Stack.bit (z i) := by
    simp only [f, prod_mul_distrib, law]
    simp
  have h₂ (j : Fin m) : ∑ b, f j b = if j = i then r.p i else 1 := by
    by_cases h : j = i <;> simp [h, f, prob, Stack.bit]
  have h := Fintype.prod_sum (κ := fun _ => Bool) f
  simp only [h₁, h₂] at h
  simpa [Stack.History.avg] using h.symm

theorem unit_mean (i : Fin m) : r.law.avg (fun z => r.wt z i) = 1 := by
  have he (z : Bits m) : r.wt z i = (r.p i)⁻¹ * Stack.bit (z i) := by simp [wt, Stack.bit]
  simp only [he]
  rw [Stack.History.scale, marginal, inv_mul_cancel₀ (r.pos i).ne']

end Rates
end KE01.TracePower

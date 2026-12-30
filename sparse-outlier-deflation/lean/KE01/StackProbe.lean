import KE01.StackMoments

/-! # Deterministic perturbation estimates for leverage probes -/

noncomputable section
open Matrix Finset
namespace KE01.Stack

variable {n m : ℕ} {v a θ : ℝ}

private theorem symm_form {M : Mat n} (h : Mᵀ = M) (x y : Vec n) :
    x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  simpa only [h] using dotProduct_transpose_mulVec M x y

/-- A symmetric error bounded in the relative order gives a relative
error in the energy norm. The proof uses polarization instead of a square root. -/
theorem energy_error {G Q : Mat n} (hg : G.PosDef) (hq : Qᵀ = Q) (ht : 0 < θ)
    (h : ∀ x, |x ⬝ᵥ ((Q-G⁻¹) *ᵥ x)| ≤ θ * (x ⬝ᵥ (G⁻¹ *ᵥ x))) (b : Vec n) :
    let e := (Q-G⁻¹) *ᵥ b
    e ⬝ᵥ (G *ᵥ e) ≤ θ^2 * (b ⬝ᵥ (G⁻¹ *ᵥ b)) := by
  intro e
  have hG : Gᵀ = G := (Matrix.isHermitian_iff_isSymm.mp hg.isHermitian).eq
  have hD : (Q-G⁻¹)ᵀ = Q-G⁻¹ := by rw [transpose_sub, hq, transpose_nonsing_inv, hG]
  let y := G *ᵥ e
  have h₁ := (abs_le.mp (h (y + θ • b))).2
  have h₂ := (abs_le.mp (h (y - θ • b))).1
  have hi : G⁻¹ *ᵥ y = e := by
    unfold y
    rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hg.isUnit), one_mulVec]
  have hb : b ⬝ᵥ ((Q-G⁻¹) *ᵥ y) = e ⬝ᵥ y := by
    rw [symm_form hD, dotProduct_comm]
  have he : y ⬝ᵥ ((Q-G⁻¹) *ᵥ b) = e ⬝ᵥ y := dotProduct_comm _ _
  simp only [mulVec_add, mulVec_sub, mulVec_smul, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    hb, he, hi, dotProduct_comm y e] at h₁ h₂
  change e ⬝ᵥ y ≤ _
  apply le_of_mul_le_mul_left _ ht
  linarith only [h₁,h₂]

def approxProbe (X : Rect m n) (Q : Mat n) (a : ℝ) (s : Fin (m+n) → Bool) : Vec m :=
  X *ᵥ (Q *ᵥ ((augment X a)ᵀ *ᵥ signs s))

theorem perturbation (X : Rect m n) (hv : 0 < v) (ha : a^2 = v)
    (Q : Mat n) (hq : Qᵀ = Q) (ht : 0 < θ)
    (h : ∀ x : Vec n, let G := Xᵀ * X + v • (1 : Mat n);
                       |x ⬝ᵥ ((Q-G⁻¹) *ᵥ x)| ≤ θ * (x ⬝ᵥ (G⁻¹ *ᵥ x)))
    (s : Fin (m+n) → Bool) (i : Fin m) :
    (approxProbe X Q a s i - probe X v a s i)^2 ≤
      θ^2 * score X v i * (m+n : ℕ) := by
  let G := Xᵀ * X + v • (1 : Mat n)
  let e := (Q-G⁻¹) *ᵥ X i
  let y := augment X a *ᵥ e
  have hg : G.PosDef := by
    rw [show G = v • (1 : Mat n) + Xᵀ * X by unfold G; exact add_comm _ _]
    apply (PosDef.one.smul hv).add_posSemidef
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X
  have hG : Gᵀ = G := (Matrix.isHermitian_iff_isSymm.mp hg.isHermitian).eq
  have hd : (Q-G⁻¹)ᵀ = Q-G⁻¹ := by rw [transpose_sub, hq, transpose_nonsing_inv, hG]
  have hy : len2 y ≤ θ^2 * score X v i := by
    have hh := energy_error hg hq ht h (X i)
    refine le_trans (le_of_eq ?_) hh
    change len2 (join X (a • (1 : Mat n)) *ᵥ e) = e ⬝ᵥ (G *ᵥ e)
    rw [join_len, smul_mulVec, one_mulVec]
    unfold G
    rw [add_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_transpose_mulVec, dotProduct_smul]
    simp only [len2, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← ha, sq, mul_assoc]
  have hident : approxProbe X Q a s i - probe X v a s i = y ⬝ᵥ signs s := by
    let z := (augment X a)ᵀ *ᵥ signs s
    change X i ⬝ᵥ (Q *ᵥ z) - X i ⬝ᵥ (G⁻¹ *ᵥ z) = _
    rw [← dotProduct_sub, ← sub_mulVec, symm_form hd]
    change ((augment X a)ᵀ *ᵥ signs s) ⬝ᵥ e = _
    rw [dotProduct_comm, dotProduct_transpose_mulVec, dotProduct_comm]
  have hs : len2 (signs s) = ((m+n : ℕ):ℝ) := by
    rw [len2_sum]
    have hn (j) : signs s j ^ 2 = 1 := by unfold signs; split <;> norm_num
    simp [hn]
  rw [hident, ← hs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hy (len2_nonneg _))
  rw [len2_sum, len2_sum]
  exact sum_mul_sq_le_sq_mul_sq _ _ _


theorem score_witness (X : Rect m n) (hv : 0 < v) (i : Fin m) :
    ∃ x : Vec n, X i = Xᵀ *ᵥ (X *ᵥ x) + v • x ∧
      score X v i = len2 (X *ᵥ x) + v * len2 x := by
  let G := Xᵀ * X + v • (1 : Mat n)
  let x := G⁻¹ *ᵥ X i
  have hg : G.PosDef := by
    rw [show G = v • (1 : Mat n) + Xᵀ * X by unfold G; exact add_comm _ _]
    apply (PosDef.one.smul hv).add_posSemidef
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X
  have hx : X i = Xᵀ *ᵥ (X *ᵥ x) + v • x := by
    have he : G *ᵥ x = X i := by
      unfold x
      rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hg.isUnit), one_mulVec]
    simpa only [G, add_mulVec, ← mulVec_mulVec, smul_mulVec, one_mulVec] using he.symm
  refine ⟨x,hx,?_⟩
  change X i ⬝ᵥ x = _
  rw [dotProduct_comm, hx, dotProduct_add, dotProduct_transpose_mulVec, dotProduct_smul]
  rfl

theorem score_nn (X : Rect m n) (hv : 0 < v) (i : Fin m) : 0 ≤ score X v i := by
  obtain ⟨x,_,h⟩ := score_witness X hv i
  rw [h]
  exact add_nonneg (len2_nonneg _) (mul_nonneg hv.le (len2_nonneg _))

/-- Adjacent-shift comparison needed by oversampling. -/
theorem score_shift (X : Rect m n) {u : ℝ} (hu : 0 < u) (huv : u ≤ v) (i : Fin m) :
    score X u i ≤ v/u * score X v i := by
  obtain ⟨x,hx,h⟩ := score_witness X (hu.trans_le huv) i
  refine (score_trial hu _ _ hx).trans ?_
  have hs : len2 (v • x) = v^2 * len2 x := by
    simp only [len2, smul_dotProduct, dotProduct_smul, smul_eq_mul, sq, mul_assoc]
  rw [h,hs]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right huv (len2_nonneg (X *ᵥ x))]

/-- A perturbed 256-probe block remains between one half and twice
the exact score if the ideal block is good. -/
theorem block_accurate (X : Rect m n) (hv : 0 < v) (ha : a^2 = v)
    (Q : Mat n) (hq : Qᵀ = Q) (ht : 0 < θ)
    (h : ∀ x : Vec n, let G := Xᵀ * X + v • (1 : Mat n);
                       |x ⬝ᵥ ((Q-G⁻¹) *ᵥ x)| ≤ θ * (x ⬝ᵥ (G⁻¹ *ᵥ x)))
    (hs : θ^2 * (m+n : ℕ) ≤ 1/400)
    (s : Fin 256 → Fin (m+n) → Bool) (i : Fin m)
    (good : (∑ j, ((probe X v a (s j) i)^2 - score X v i))^2 ≤ (64*score X v i)^2) :
    let z := (∑ j, (approxProbe X Q a (s j) i)^2)/256
    score X v i /2 ≤ z ∧ z ≤ 2 * score X v i := by
  let t := score X v i
  let f := fun j => probe X v a (s j) i
  let g := fun j => approxProbe X Q a (s j) i
  have ht0 : 0 ≤ t := score_nn X hv i
  have he (j : Fin 256) : (g j - f j)^2 ≤ t/400 := by
    apply le_trans (perturbation X hv ha Q hq ht h _ _)
    change θ^2 * t * (m+n : ℕ) ≤ t/400
    linarith only [mul_le_mul_of_nonneg_right hs ht0]
  have h₁ (j : Fin 256) : 3/4 * f j ^ 2 - 3 * (t/400) ≤ g j ^ 2 := by
    linarith only [he j, sq_nonneg (4*g j - 3*f j)]
  have h₂ (j : Fin 256) : g j ^ 2 ≤ 3/2 * f j ^ 2 + 3 * (t/400) := by
    linarith only [he j, sq_nonneg (2*g j - 3*f j)]
  have h₃ := sum_le_sum (s := univ) fun j _ => h₁ j
  have h₄ := sum_le_sum (s := univ) fun j _ => h₂ j
  change (∑ j, (f j ^ 2 - t))^2 ≤ (64*t)^2 at good
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, Nat.cast_ofNat] at good h₃ h₄
  obtain ⟨hl,hu⟩ := (abs_le_of_sq_le_sq' good (by positivity))
  change t/2 ≤ (∑ j, g j ^ 2)/256 ∧ (∑ j, g j ^ 2)/256 ≤ 2*t
  constructor <;> linarith only [hl,hu,h₃,h₄,ht0]


def IsMedian {h : ℕ} (z : Fin h → ℝ) (a : ℝ) : Prop :=
  h ≤ 2 * (univ.filter (fun i => z i ≤ a)).card ∧
  h ≤ 2 * (univ.filter (fun i => a ≤ z i)).card

theorem exists_median {h : ℕ} (z : Fin h → ℝ) : ∃ a, IsMedian z a := by
  by_cases hh : h = 0
  · exact ⟨0, by simp [IsMedian,hh]⟩
  let T := univ.filter fun j => h ≤ 2 * (univ.filter (fun i => z i ≤ z j)).card
  have ht : T.Nonempty := by
    obtain ⟨j,_,hj⟩ := exists_max_image univ z ⟨⟨0, Nat.pos_of_ne_zero hh⟩, mem_univ _⟩
    have he : univ.filter (fun i => z i ≤ z j) = univ := filter_true_of_mem hj
    exact ⟨j, mem_filter.mpr ⟨mem_univ j, by rw [he,card_fin]; omega⟩⟩
  obtain ⟨j,hj,hmin⟩ := exists_min_image T z ht
  refine ⟨z j,(mem_filter.mp hj).2,?_⟩
  let U := univ.filter (fun i => z i < z j)
  have he : U.card + (univ.filter (fun i => z j ≤ z i)).card = h := by
    simpa [U] using card_filter_add_card_filter_not (s := univ) (fun i => z i < z j)
  by_contra! hd
  have hu : U.Nonempty := card_pos.mp (by omega)
  obtain ⟨i,hi,hmax⟩ := exists_max_image U z hu
  have hsub : U ⊆ univ.filter (fun a => z a ≤ z i) :=
    fun a ha => mem_filter.mpr ⟨mem_univ _, hmax _ ha⟩
  have hmem : i ∈ T := mem_filter.mpr ⟨mem_univ _, by have := card_le_card hsub; omega⟩
  exact (not_lt.mpr (hmin _ hmem)) (mem_filter.mp hi).2

def middle {h : ℕ} (z : Fin h → ℝ) := Classical.choose (exists_median z)

private theorem bad_majority {h : ℕ} (z : Fin h → ℝ) (lo hi : ℝ)
    (bad : Fin h → Prop) [DecidablePred bad]
    (hgood : ∀ i, ¬ bad i → lo ≤ z i ∧ z i ≤ hi)
    (hf : ¬(lo ≤ middle z ∧ middle z ≤ hi)) :
    h ≤ 2 * (univ.filter bad).card := by
  obtain ⟨hl,hr⟩ := Classical.choose_spec (exists_median z)
  by_cases h₁ : lo ≤ middle z
  · have h₂ : hi < middle z := lt_of_not_ge fun e => hf ⟨h₁,e⟩
    refine hr.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    exact fun i hi => mem_filter.mpr ⟨mem_univ _, by
      by_contra hn
      exact (not_lt.mpr ((mem_filter.mp hi).2.trans (hgood i hn).2)) h₂⟩
  · refine hl.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    exact fun i hi => mem_filter.mpr ⟨mem_univ _, by
      by_contra hn
      exact h₁ ((hgood i hn).1.trans (mem_filter.mp hi).2)⟩

def estimate {b : ℕ} (X : Rect m n) (Q : Mat n) (a : ℝ)
    (i : Fin m) (s : Fin b → Fin 256 → Fin (m+n) → Bool) : ℝ :=
  middle fun t => (∑ j, (approxProbe X Q a (s t j) i)^2)/256

/-- Coordinate failure probability for the actual median estimator, with
a relative-order approximation to the ridge inverse, including zero scores. -/
theorem estimate_failure (X : Rect m n) (hv : 0 < v) (ha : a^2 = v)
    (Q : Mat n) (hq : Qᵀ = Q) (ht : 0 < θ)
    (h : ∀ x : Vec n, let G := Xᵀ * X + v • (1 : Mat n);
                       |x ⬝ᵥ ((Q-G⁻¹) *ᵥ x)| ≤ θ * (x ⬝ᵥ (G⁻¹ *ᵥ x)))
    (hs : θ^2 * (m+n : ℕ) ≤ 1/400) (i : Fin m) (b : ℕ) :
    (∑ s : Fin b → Fin 256 → Fin (m+n) → Bool
      with ¬(score X v i /2 ≤ estimate X Q a i s ∧ estimate X Q a i s ≤ 2 * score X v i),
      ∏ j, (draws 256 (m+n)).mass (s j)) ≤ (11/16)^b := by
  let bad := fun s : Fin 256 → Fin (m+n) → Bool =>
    (64 * score X v i)^2 < (∑ j, ((probe X v a (s j) i)^2 - score X v i))^2
  have hb : (∑ s with bad s, (draws 256 (m+n)).mass s) ≤ 1/8 := by
    rcases (score_nn X hv i).eq_or_lt with h0|hp
    · simp [bad, probe_zero X hv ha i h0.symm, ← h0]
    · exact block_failure X hv ha i hp
  refine le_trans ?_ (majority _ bad hb b)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun s _ _ => prod_nonneg
    fun j _ => (draws 256 (m+n)).nn (s j))
  intro s hmem
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  exact bad_majority (fun t => (∑ j, (approxProbe X Q a (s t j) i)^2)/256)
    _ _ (fun j => bad (s j))
    (fun j hj => block_accurate X hv ha Q hq ht h hs (s j) i (le_of_not_gt hj))
    (mem_filter.mp hmem).2


/-- Rounded inclusion window. The floor f is the positive additive
minimum before rounding. Rounding up to a power of one fourth and
capping at one gives exactly the two bounds on p used here. -/
theorem probability_window (X : Rect m n) (i : Fin m)
    {u g e h p f : ℝ} (hu : 0 < u) (hg : 1 ≤ g) (hh : 0 ≤ h)
    (hf : 0 ≤ f) (hf' : f ≤ 1)
    (he : score X (g*u) i / 2 ≤ e ∧ e ≤ 2 * score X (g*u) i)
    (hp : min 1 (2*h*g*e + f) ≤ p ∧ p ≤ min 1 (4*(2*h*g*e + f))) :
    min 1 (h * score X u i) ≤ p ∧ f ≤ p ∧
      p ≤ 16*h*g*score X (g*u) i + 4*f ∧ p ≤ 1 := by
  have hg₀ : 0 ≤ g := by linarith
  have hs := score_shift X hu (le_mul_of_one_le_left hu.le hg) i
  rw [mul_div_cancel_right₀ _ hu.ne'] at hs
  have h₁ := mul_le_mul_of_nonneg_left he.1 (mul_nonneg hh hg₀)
  have h₂ := mul_le_mul_of_nonneg_left he.2 (mul_nonneg hh hg₀)
  have h₃ := mul_le_mul_of_nonneg_left hs hh
  have h₄ := mul_nonneg hh (score_nn X hu i)
  refine ⟨(min_le_min_left _ ?_).trans hp.1, (le_min hf' ?_).trans hp.1,
    (hp.2.trans (min_le_right _ _)).trans ?_, hp.2.trans (min_le_left _ _)⟩
  · linarith only [h₁,h₃,hf]
  · linarith only [h₁,h₃,h₄]
  · linarith only [h₂]

end KE01.Stack

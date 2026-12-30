import KE01.Endpoint
import KE01.StackSampler

/-! # From singular values to stack sizes for a sparse square matrix

The endpoint switches to the full matrix if the shift already controls
its tail Frobenius energy. The estimates take the ridge marginal bounds,
rather than an entire solver or spectral approximation oracle, as hypotheses.
-/

noncomputable section
open Finset Matrix
namespace KE01.Stack

variable {n k d : ℕ} {A : Mat n}

def source (A : Mat n) : Finset (Fin n × Fin n) :=
  univ.filter (fun i => A i.1 i.2 ≠ 0)

theorem source_card (A : Mat n) : (source A).card = nnz A := by
  rw [source, card_filter, Fintype.sum_prod_type]
  simp only [nnz, rowWidth, card_filter]

theorem sampled_nnz (R : Mat n) (hR : ∀ i j, A i j = 0 → R i j = 0)
    {r c : Fin n → Bool} {w z : Vec n}
    (hr : ∀ i, r i = false → w i = 0) (hc : ∀ i, c i = false → z i = 0) :
    nnz (diagonal w * R * diagonal z) ≤ kept (source A) r c := by
  rw [← source_card]
  apply card_le_card
  intro i hi
  simp only [source, mem_filter, mem_univ, true_and, Bool.and_eq_true,
    Matrix.mul_diagonal, diagonal_mul] at hi ⊢
  refine ⟨fun h => hi (by simp [hR _ _ h]), ?_, ?_⟩
  · by_contra! hn
    exact hi (by simp [hr _ (Bool.eq_false_iff.mpr hn)])
  · by_contra! hn
    exact hi (by simp [hc _ (Bool.eq_false_iff.mpr hn)])

theorem endpoint_support (A : Mat n) (d k : ℕ) (i j : Fin n) (h : A i j = 0) :
    endpoint A d k i j = 0 := by
  unfold endpoint
  split
  · exact h
  · simp [terminal, cross_apply, h]

variable {Ω Λ : Type} [Fintype Ω] [Fintype Λ]

/-- Expected numbers of rows and columns at the endpoint, each at most
5ak + nf given ridge multiplier a and additive floor f. -/
theorem final_counts (hd : 0 < d) (hN : n ≤ k*d ∨ nnz A ≤ k*d^2)
    (p : History Ω) (q : Ω → History Λ)
    (r : Ω → Fin n → Bool) (c : Ω → Λ → Fin n → Bool)
    {v a f : ℝ} (hv : 0 < v) (hscale : d * sv A k ^ 2 ≤ v) (ha : 0 ≤ a) (hf : 0 ≤ f)
    {w : Ω → Vec n} (hw : ∀ i, p.avg (fun s => (w s i)^2) ≤ 1)
    (hr : ∀ i, p.avg (fun h => bit (r h i)) ≤ a * score (endpoint A d k) v i + f)
    (hc : ∀ s i, (q s).avg (fun t => bit (c s t i)) ≤
      a * score (diagonal (w s) * endpoint A d k)ᵀ v i + f) :
    p.avg (fun s => (selected (r s) : ℝ)) ≤ 5*a*k + n*f ∧
    p.avg (fun s => (q s).avg (fun t => (selected (c s t) : ℝ))) ≤ 5*a*k + n*f := by
  obtain ⟨L,E,hX,hk,_,hE⟩ := (endpoint_structure hd hN).2
  change frob2 E ≤ 3*(k:ℝ)*d*sv A k ^ 2 at hE
  have hg : a * (L.rank + frob2 E/v) + n*f ≤ 5*a*k + n*f := by
    have he : frob2 E/v ≤ 3*k := by
      apply (div_le_iff₀ hv).mpr
      linarith only [hE, mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ 3*(k:ℝ))]
    have hl : (L.rank:ℝ) ≤ 2*k := by exact_mod_cast hk
    linarith only [mul_le_mul_of_nonneg_left (add_le_add hl he) ha]
  exact ⟨(row_count p r hX hv ha hr).trans hg, (column_count p q c hX hv ha hf hw hc).trans hg⟩


private theorem adjacent_witness {Y : Mat n} (hd : 0 < d) (hN : n ≤ k*d ∨ nnz A ≤ k*d^2)
    (hy : Y = A ∨ Y = endpoint A d k) :
    ∃ L E : Mat n, Y = L + E ∧ L.rank ≤ 2*k ∧ SqBound E (4 * sv A k ^ 2) := by
  rcases hy with rfl|rfl
  · obtain ⟨L,E,hA,hr,he⟩ := truncate_svd Y k
    refine ⟨L,E,hA, by omega, fun x => (he x).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (sv Y k)]) (len2_nonneg _)
  · obtain ⟨L,E,hA,hr,he,_⟩ := (endpoint_structure hd hN).2
    exact ⟨L,E,hA,hr,he⟩

/-- Actual sparse coordinate count after row and adaptive column thinning.
Both scales and the ridge multipliers appear explicitly. No sample must
preserve all of the ambient space or have bounded operator norm. The
calculations of the score estimates and the solver are separate questions. -/
theorem expected_entries {Y R : Mat n} (hd : 0 < d) (hN : n ≤ k*d ∨ nnz A ≤ k*d^2)
    (hY : Y = A ∨ Y = endpoint A d k) (hR : R = A ∨ R = Y)
    (p : History Ω) (q : Ω → History Λ)
    (r : Ω → Fin n → Bool) (c : Ω → Λ → Fin n → Bool)
    {w z : Ω → Vec n} (hw : ∀ i, p.avg (fun a => (w a i)^2) ≤ 1)
    (hz : ∀ i, p.avg (fun a => (z a i)^2) ≤ 1)
    {u v a f g j : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ha : 0 ≤ a) (hf : 0 ≤ f) (hg : 0 ≤ g) (hj : 0 ≤ j)
    (hr : ∀ i, p.avg (fun h => bit (r h i)) ≤ a * score R v i + f)
    (hc : ∀ h i, (q h).avg (fun t => bit (c h t i)) ≤
      g * score (paired A Y (w h) (z h))ᵀ u i + j)
    (rowMul : Ω → Vec n) (colMul : Ω → Λ → Vec n)
    (hrm : ∀ h i, r h i = false → rowMul h i = 0)
    (hcm : ∀ h t i, c h t i = false → colMul h t i = 0) :
    p.avg (fun h => (q h).avg fun t =>
      (nnz (diagonal (rowMul h) * R * diagonal (colMul h t)) : ℝ)) ≤
      9*a*g*(k:ℝ)^2 +
      ((a*(4*sv A k^2/v)+f)*g + (g*(8*sv A k^2/u)+j))*nnz A := by
  have hsub (i j : Fin n) (h : A i j = 0) : R i j = 0 := by
    rcases hR with hR|hR
    · exact hR.symm ▸ h
    rw [hR]
    rcases hY with hY|hY
    · rw [hY]; exact h
    rw [hY]
    exact endpoint_support _ _ _ _ _ h
  obtain ⟨L,E,hA,hk,he⟩ := truncate_svd A k
  obtain ⟨K,H,hy,hl,hh⟩ := adjacent_witness hd hN hY
  have he' : SqBound E (4 * sv A k ^ 2) :=
    fun x => (he x).trans (mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg (sv A k)]) (len2_nonneg _))
  have hm := paired_support (source A) p q r c hA hy hR (k := k) (by omega)
    (by positivity) he' hh (transpose_bound he') (transpose_bound hh)
    hw hz hu hv ha hf hg hj hr hc
  rw [source_card, show 2 * (4 * sv A k ^ 2) = 8 * sv A k ^ 2 by ring] at hm
  apply le_trans _ hm
  apply p.mono
  intro h
  apply (q h).mono
  exact fun t => Nat.cast_le.mpr (sampled_nnz R hsub (hrm h) (hcm h t))


/-- Old first or second moment estimates are inherited by later histories
when the retained values are nonnegative. -/
theorem History.inherit_bound (p : History Ω) (q : Ω → History Λ) (live : Ω → Λ → Bool)
    (f : Ω → ℝ) (hf : ∀ s, 0 ≤ f s) :
    (p.extend q live).avg (fun u => f u.1) ≤ p.avg f :=
  (p.extend_le q live _ (fun u => hf u.1)).trans (p.mono (fun s => (q s).const (hf s)))

/-- The squared weights of the retained rows have mean at most one,
including a possible rejection depending on the draw. -/
theorem History.weight_moment (p : History Ω) (q : Ω → History Λ) (live : Ω → Λ → Bool)
    (r : Ω → Λ → Bool) (prob a : Ω → ℝ) (hp : ∀ s, 0 < prob s)
    (hr : ∀ s, (q s).avg (fun t => bit (r s t)) = prob s)
    (ha : ∀ s, a s ^ 2 = (prob s)⁻¹) :
    (p.extend q live).avg (fun u => (if r u.1 u.2 then a u.1 else 0)^2) ≤ 1 := by
  have he (u : Ω × Λ) : (if r u.1 u.2 then a u.1 else 0)^2 =
      (prob u.1)⁻¹ * bit (r u.1 u.2) := by
    cases h : r u.1 u.2 <;> simp [bit,ha]
  simp only [he]
  exact p.inverse_weight q live (f := fun u => bit (r u.1 u.2)) hp (fun _ => bit_nn _) hr

/-- The explicit upper bound in expected_entries reduces to a sum of a
k² term and a decaying input-size term under the ridge schedule. Here h
absorbs the constant in the upper sampling bound, g and t are the two
shift ratios, and f₀ is the floor before multiplication by h. -/
theorem scheduled_bound {u v ρ h g t b f₀ : ℝ} {N : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hρ : 0 < ρ) (hh : 1 ≤ h)
    (hg : 0 ≤ g)
    (hu' : g*ρ*b ≤ u) (hv' : t*ρ*b ≤ v) (hf : f₀*ρ ≤ 1) :
    9*(h*t)*(h*g)*(k:ℝ)^2 +
      ((h*t*(4*b/v)+h*f₀)*(h*g) + (h*g*(8*b/u)+h*f₀))*N ≤
      9*h^2*(g*t*(k:ℝ)^2 + (1+g)*N/ρ) := by
  have hh' : 0 ≤ h := by linarith
  have h₁ : t * (4*b/v) ≤ 4/ρ := by
    rw [← mul_div_assoc, div_le_div_iff₀ hv hρ]
    linarith only [hv']
  have h₂ : g * (8*b/u) ≤ 8/ρ := by
    rw [← mul_div_assoc, div_le_div_iff₀ hu hρ]
    linarith only [hu']
  have h₃ : f₀ ≤ 1/ρ := (le_div_iff₀ hρ).mpr hf
  have hr : h*t*(4*b/v)+h*f₀ ≤ 5*h/ρ := by
    simp only [div_eq_mul_inv] at h₁ h₃ ⊢
    linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₃) hh']
  have hc : h*g*(8*b/u)+h*f₀ ≤ 9*h/ρ := by
    simp only [div_eq_mul_inv] at h₂ h₃ ⊢
    linarith only [mul_le_mul_of_nonneg_left (add_le_add h₂ h₃) hh']
  have hsum : (h*t*(4*b/v)+h*f₀)*(h*g) + (h*g*(8*b/u)+h*f₀) ≤
      9*h^2*(1+g)/ρ := by
    have hx : 0 ≤ h*(h-1)/ρ := div_nonneg (mul_nonneg hh' (sub_nonneg.mpr hh)) hρ.le
    have hy : 0 ≤ h^2*g/ρ := by positivity
    simp only [div_eq_mul_inv] at hr hc hx hy ⊢
    linarith only [mul_le_mul_of_nonneg_right hr (mul_nonneg hh' hg), hc, hx, hy]
  simp only [div_eq_mul_inv] at hsum ⊢
  linarith only [mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg (α := ℝ) N)]


/-- The number of compressed columns on an interior edge. The matrices
used to sample the same columns can come from different adjacent shifts. -/
theorem interior_columns {Y : Mat n} (hd : 0 < d) (hN : n ≤ k*d ∨ nnz A ≤ k*d^2)
    (hY : Y = A ∨ Y = endpoint A d k)
    (p : History Ω) (q : Ω → History Λ) (c : Ω → Λ → Fin n → Bool)
    {w z : Ω → Vec n} (hw : ∀ i, p.avg (fun a => (w a i)^2) ≤ 1)
    (hz : ∀ i, p.avg (fun a => (z a i)^2) ≤ 1)
    {u g j : ℝ} (hu : 0 < u) (hg : 0 ≤ g) (hj : 0 ≤ j)
    (hc : ∀ h i, (q h).avg (fun t => bit (c h t i)) ≤
      g * score (paired A Y (w h) (z h))ᵀ u i + j) :
    p.avg (fun h => (q h).avg fun t => (selected (c h t) : ℝ)) ≤
      3*g*k + n*(g*(8*sv A k^2/u)+j) := by
  obtain ⟨L,E,hA,hk,he⟩ := truncate_svd A k
  obtain ⟨K,H,hy,hl,hh⟩ := adjacent_witness hd hN hY
  obtain ⟨Q,hQ,hQL,hQK,hq⟩ := joint_range Lᵀ Kᵀ
  rw [rank_transpose, rank_transpose] at hq
  have ht : Q.trace ≤ 3*(k:ℝ) := hq.trans (by exact_mod_cast (show L.rank + K.rank ≤ 3*k by omega))
  have he' : SqBound E (4 * sv A k ^ 2) :=
    fun x => (he x).trans (mul_le_mul_of_nonneg_right
      (by nlinarith [sq_nonneg (sv A k)]) (len2_nonneg _))
  have hp (i : Fin n) : p.avg (fun h => (q h).avg fun t => bit (c h t i)) ≤
      g * Q i i + (g*(8*sv A k^2/u)+j) := by
    let x := (Pi.single i 1 : Vec n) - Q *ᵥ Pi.single i 1
    have hxi : len2 x ≤ 1 := by
      refine (hQ.complement _).trans ?_
      simp [len2, dotProduct, Pi.single_apply]
    have he₁ : p.avg (fun h => len2 (paired E H (w h) (z h) *ᵥ x)) ≤ 8 * sv A k ^ 2 := by
      refine (paired_tail p hw hz x
        ((he' _).trans (mul_le_of_le_one_right (by positivity) hxi))
        ((hh _).trans (mul_le_of_le_one_right (by positivity) hxi))).trans ?_
      linarith
    have hb (h : Ω) : (q h).avg (fun t => bit (c h t i)) ≤
        g*Q i i + (g*(len2 (paired E H (w h) (z h) *ᵥ x)/u)+j) := by
      have hD : (paired A Y (w h) (z h))ᵀ =
          (paired L K (w h) (z h))ᵀ + (paired E H (w h) (z h))ᵀ := by
        rw [hA, hy, paired_add, transpose_add]
      have hs := score_projection hu hQ (paired_projection hQ hQL hQK _ _) hD i
      rw [transpose_transpose] at hs
      apply (hc h i).trans
      unfold x
      linarith only [mul_le_mul_of_nonneg_left hs hg]
    refine (p.mono hb).trans ?_
    rw [History.add, History.add, History.scale, History.scale]
    refine add_le_add (mul_le_mul_of_nonneg_left (p.const (hQ.range_diag i).1) hg)
      (add_le_add (mul_le_mul_of_nonneg_left ?_ hg) (p.const hj))
    refine le_trans ?_ (div_le_div_of_nonneg_right he₁ hu.le)
    simp only [History.avg, ← mul_div_assoc, Finset.sum_div, le_refl]
  simp only [selected_eq, History.exchange]
  refine (sum_le_sum fun i _ => hp i).trans ?_
  rw [sum_add_distrib, ← Finset.mul_sum, sum_const, card_fin, nsmul_eq_mul]
  apply add_le_add _ le_rfl
  change g * Q.trace ≤ _
  linarith only [mul_le_mul_of_nonneg_left ht hg]

end KE01.Stack

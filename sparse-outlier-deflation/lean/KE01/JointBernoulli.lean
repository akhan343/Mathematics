import KE01.RidgeConcentration
import KE01.StackApplications

/-! # Fresh shared column sampling and removal of padded rows

The selector has exactly the number of retained coordinates. Padding
does not affect an energy, a support count, or the shared comparison. -/

noncomputable section
open Matrix Finset
namespace KE01.TracePower
open KE01.Stack
variable {n m d t : ℕ} {u : ℝ}

def keptRows (z : Bits m) : Finset (Fin m) := univ.filter fun i => z i

def pad (z : Bits m) : Rect m (selected z) := selector (keptRows z)

theorem pad_gram (z : Bits m) : (pad z)ᵀ * pad z = 1 := selector_gram _

theorem pad_len (z : Bits m) (x : Vec (selected z)) :
    len2 (pad z *ᵥ x) = len2 x := by
  unfold len2
  rw [dotProduct_mulVec, vecMul_mulVec, pad_gram, vecMul_one]

theorem selector_nnz (s : Finset (Fin m)) (A : Rect s.card n) :
    nnz (selector s * A) = nnz A := by
  let e : Fin s.card ↪o Fin m := s.orderEmbOfFin rfl
  have he (i : Fin s.card) : (selector s * A) (e i) = A i := by
    funext j
    simp [selector, e, Matrix.mul_apply]
  have hz (i : Fin m) (hi : i ∉ s) : rowWidth (selector s * A) i = 0 := by
    have hv (j : Fin n) : (selector s * A) i j = 0 := by
      rw [Matrix.mul_apply]
      apply sum_eq_zero
      intro k _
      have hne : i ≠ s.orderEmbOfFin rfl k := by
        rintro rfl
        exact hi (s.orderEmbOfFin_mem rfl _)
      simp [selector, hne]
    simp [rowWidth, hv]
  unfold nnz
  have hsubset : (∑ i ∈ s, rowWidth (selector s * A) i) = ∑ i, rowWidth (selector s * A) i :=
    sum_subset (subset_univ _) (fun i _ hi => hz i hi)
  rw [← hsubset]
  symm
  refine sum_bij (fun i _ => e i) (fun i _ => s.orderEmbOfFin_mem rfl i)
    (fun _ _ _ _ hij => e.injective hij) ?_ ?_
  · intro i hi
    have hr : i ∈ Set.range e := by
      unfold e
      rw [s.range_orderEmbOfFin rfl]
      exact hi
    obtain ⟨j, hj⟩ := hr
    exact ⟨j, mem_univ _, hj⟩
  · intro i _
    simp only [rowWidth, he]

theorem pad_nnz (z : Bits m) (A : Rect (selected z) n) :
    nnz (pad z * A) = nnz A := selector_nnz (keptRows z) A

theorem joint_of_sample (B : Rect m n) (F : Rect d n) {S : Rect t n}
    (h : Approx (join B F)ᵀ (S * (join B F)ᵀ) u) : Joint B F S u := by
  intro y z
  let x : Vec (m+d) := Fin.append y z
  have hl : len2 x = len2 y + len2 z := by
    simp only [len2_sum, Fin.sum_univ_add, x, Fin.append_left, Fin.append_right]
  have he : (join B F)ᵀ *ᵥ x = Bᵀ *ᵥ y + Fᵀ *ᵥ z := by
    funext j
    simp only [mulVec, dotProduct, transpose_apply, Fin.sum_univ_add, x, Fin.append_left,
      Fin.append_right, join_left, join_right, Pi.add_apply]
  simpa only [Stack.ridge, ← mulVec_mulVec, hl, he] using h x

theorem joint_unpad {B : Rect m n} {F : Rect d n} {S : Rect t n}
    (z : Bits m) (y : Bits d)
    {B' : Rect (selected z) n} {F' : Rect (selected y) n}
    (hB : pad z * B' = B) (hF : pad y * F' = F)
    (h : Joint B F S u) : Joint B' F' S u := by
  intro b f
  simpa only [← hB, ← hF, transpose_mul, ← mulVec_mulVec, pad_len,
    show (pad z)ᵀ *ᵥ (pad z *ᵥ b) = b by rw [mulVec_mulVec, pad_gram, one_mulVec],
    show (pad y)ᵀ *ᵥ (pad y *ᵥ f) = f by rw [mulVec_mulVec, pad_gram, one_mulVec]]
      using h (pad z *ᵥ b) (pad y *ᵥ f)

namespace Rates

variable (r : Rates m)

def D (z : Bits m) : Mat m := diagonal (fun i => Real.sqrt (r.wt z i))

def S (z : Bits m) : Rect (selected z) m := packed (r.D z) (keptRows z)

theorem pad_S (z : Bits m) : pad z * r.S z = r.D z := by
  ext i j
  refine (selector_packed (r.D z) (keptRows z) i j).trans ?_
  split
  · rfl
  next h =>
    have hz : z i = false := by simpa [keptRows] using h
    by_cases he : i = j
    · subst j
      simp [D, wt, hz]
    · simp [D, he]

theorem pad_sample (z : Bits m) (X : Rect m n) :
    pad z * (r.S z * X) = r.sample X z := by
  rw [← Matrix.mul_assoc, pad_S]
  rfl

theorem sample_len (z : Bits m) (X : Rect m n) (x : Vec n) :
    len2 (r.sample X z *ᵥ x) = len2 ((r.S z * X) *ᵥ x) := by
  rw [← pad_sample, ← mulVec_mulVec, pad_len]

theorem sample_nnz (z : Bits m) (X : Rect m n) :
    nnz (r.S z * X) = nnz (r.sample X z) := by
  rw [← pad_sample, pad_nnz]

theorem sample_compact (z : Bits m) (X : Rect m n) :
    Approx X (r.S z * X) u ↔ Approx X (r.sample X z) u := by
  simp only [Approx, Stack.ridge, sample_len]

theorem rows (X : Rect m n) (hu : 0 < u) {L : ℕ} (hL : 10 ≤ L) (hn : n ≤ 2^L)
    (hscore : ∀ i, min 1 (1000 * L * score X u i) ≤ r.p i) :
    ∃ bad : Finset (Bits m),
      (∑ z ∈ bad, r.law.mass z) ≤ 1/(10^8 * (L:ℝ)^6) ∧
      ∀ z ∉ bad, Approx X (r.S z * X) u := by
  obtain ⟨bad,hb,h⟩ := r.ridge_sampling X hu hL hn hscore
  exact ⟨bad,hb,fun z hz => (r.sample_compact z X).mpr (h z hz)⟩

theorem joint (B : Rect n m) (F : Rect d m) (hu : 0 < u)
    {L : ℕ} (hL : 10 ≤ L) (hn : n+d ≤ 2^L)
    (hscore : ∀ i, min 1 (1000 * L * score (join B F)ᵀ u i) ≤ r.p i) :
    ∃ bad : Finset (Bits m),
      (∑ z ∈ bad, r.law.mass z) ≤ 1/(10^8 * (L:ℝ)^6) ∧
      ∀ z ∉ bad, Joint B F (r.S z) u := by
  obtain ⟨bad,hb,h⟩ := r.rows (join B F)ᵀ hu hL hn hscore
  exact ⟨bad,hb,fun z hz => joint_of_sample B F (h z hz)⟩

theorem compact_nnz (c : Rates n) (X : Rect m n) (z : Bits m) (y : Bits n) :
    nnz (r.S z * X * (c.S y)ᵀ) = nnz (r.D z * X * c.D y) := by
  let Y := r.S z * X * (c.S y)ᵀ
  have he : pad z * Y * (pad y)ᵀ = r.D z * X * c.D y := by
    have ht : (c.S y)ᵀ * (pad y)ᵀ = c.D y := by
      rw [← transpose_mul, pad_S]
      simp [D]
    unfold Y
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pad_S, Matrix.mul_assoc, ht]
  rw [← he, ← nnz_trans (pad z * Y * (pad y)ᵀ), transpose_mul, transpose_transpose,
    pad_nnz, nnz_trans, pad_nnz]

theorem compact_kept (c : Rates m) {A : Mat m} (X : Mat m)
    (hX : ∀ i j, A i j = 0 → X i j = 0) (z y : Bits m) :
    nnz (r.S z * X * (c.S y)ᵀ) ≤ kept (source A) z y := by
  rw [compact_nnz]
  apply sampled_nnz X hX
  · intro i hi
    simp [wt, hi]
  · intro i hi
    simp [wt, hi]

theorem joint_compact (p : Rates n) (q : Rates d)
    (X : Rect n m) (Y : Rect d m) (x : Bits n) (y : Bits d) (hu : 0 < u)
    {L : ℕ} (hL : 10 ≤ L) (hn : n+d ≤ 2^L)
    (hscore : ∀ i, min 1 (1000 * L * score (join (p.sample X x) (q.sample Y y))ᵀ u i) ≤ r.p i) :
    ∃ bad : Finset (Bits m),
      (∑ z ∈ bad, r.law.mass z) ≤ 1/(10^8 * (L:ℝ)^6) ∧
      ∀ z ∉ bad, Joint (p.S x * X) (q.S y * Y) (r.S z) u := by
  obtain ⟨bad,hb,h⟩ := r.joint _ _ hu hL hn hscore
  exact ⟨bad,hb,fun z hz => joint_unpad x y (p.pad_sample x X) (q.pad_sample y Y) (h z hz)⟩


/-- Leverage of columns depends only on the unpadded Gram matrix.
These inverses are used to prove the identity, not to evaluate the scores. -/
theorem score_gram (X : Rect n m) (hu : 0 < u) (i : Fin m) :
    score Xᵀ u i = ((Xᵀ * X + u • (1 : Mat m))⁻¹ * (Xᵀ * X)) i i := by
  let P := Xᵀ * X + u • (1 : Mat m)
  let Q := X * Xᵀ + u • (1 : Mat n)
  have hp : IsUnit P.det := by
    have h : (Xᵀ * X).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self X
    unfold P
    rw [add_comm, ← isUnit_iff_isUnit_det]
    exact ((PosDef.one.smul hu).add_posSemidef h).isUnit
  have hq : IsUnit Q.det := by
    have h : (X * Xᵀ).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose X
    unfold Q
    rw [add_comm, ← isUnit_iff_isUnit_det]
    exact ((PosDef.one.smul hu).add_posSemidef h).isUnit
  have h : P * Xᵀ = Xᵀ * Q := by
    simp only [P, Q, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have he : Xᵀ * Q⁻¹ = P⁻¹ * Xᵀ := by
    calc
      _ = P⁻¹ * (P * Xᵀ) * Q⁻¹ := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ hp, Matrix.one_mul]
      _ = _ := by
        rw [h, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hq, Matrix.mul_one]
  rw [score, transpose_transpose]
  change Xᵀ i ⬝ᵥ (Q⁻¹ *ᵥ Xᵀ i) = (P⁻¹ * (Xᵀ * X)) i i
  rw [← Matrix.mul_assoc, ← he, Matrix.mul_assoc]
  simp only [dotProduct, mulVec, Matrix.mul_apply, transpose_apply]

theorem gram_join (X : Rect n m) (Y : Rect d m) :
    (join X Y)ᵀ * join X Y = Xᵀ * X + Yᵀ * Y := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, Fin.sum_univ_add,
    join_left, join_right]

theorem gram_pad (z : Bits n) (X : Rect (selected z) m) :
    (pad z * X)ᵀ * (pad z * X) = Xᵀ * X := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (pad z)ᵀ, pad_gram, Matrix.one_mul]

theorem sample_score (z : Bits m) (X : Rect m n) (hu : 0 < u) (i : Fin n) :
    score (r.sample X z)ᵀ u i = score (r.S z * X)ᵀ u i := by
  rw [score_gram _ hu, score_gram _ hu, ← pad_sample, gram_pad]

theorem paired_score (p : Rates n) (q : Rates d)
    (X : Rect n m) (Y : Rect d m) (x : Bits n) (y : Bits d) (hu : 0 < u) (i : Fin m) :
    score (join (p.sample X x) (q.sample Y y))ᵀ u i =
      score (join (p.S x * X) (q.S y * Y))ᵀ u i := by
  rw [score_gram _ hu, score_gram _ hu, gram_join, gram_join,
    ← pad_sample, ← pad_sample, gram_pad, gram_pad]

/-- A single fresh column draw simultaneously supplies both dual estimates
and the transfer of the primal estimate. The row samples may be fixed
arbitrarily subject to their approximations. -/
theorem edge (p q : Rates n) (X Y : Rect n m) (x y : Bits n) {v : ℝ}
    (hv : 0 < v) (hvu : v ≤ u)
    (hd : ∀ a, len2 ((X - Y) *ᵥ a) ≤ 2 * u * len2 a)
    (hX : Approx X (p.sample X x) v) (hY : Approx Y (q.sample Y y) u)
    {L : ℕ} (hL : 10 ≤ L) (hn : n+n ≤ 2^L)
    (hscore : ∀ i, min 1 (1000 * L * score (join (p.sample X x) (q.sample Y y))ᵀ v i) ≤ r.p i) :
    ∃ bad : Finset (Bits m),
      (∑ z ∈ bad, r.law.mass z) ≤ 1/(10^8 * (L:ℝ)^6) ∧
      ∀ z ∉ bad,
        let B := p.S x * X
        let F := q.S y * Y
        let T := (r.S z)ᵀ
        Approx Bᵀ (B * T)ᵀ v ∧ Approx Fᵀ (F * T)ᵀ v ∧
        ∀ a, Stack.ridge (B * T) u a ≤ 91 * Stack.ridge (F * T) u a ∧
          Stack.ridge (F * T) u a ≤ 91 * Stack.ridge (B * T) u a := by
  obtain ⟨bad,hb,h⟩ := r.joint_compact p q X Y x y hv hL hn hscore
  refine ⟨bad,hb,fun z hz => ?_⟩
  exact ⟨(h z hz).block, (h z hz).swap.block,
    primal91 (hv.trans_le hvu) hvu hd (h z hz)
      ((p.sample_compact x X).mpr hX) ((q.sample_compact y Y).mpr hY)⟩

end Rates
end KE01.TracePower

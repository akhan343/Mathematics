module
public import RA18.HalfDefs
@[expose] public section
open Matrix Finset
noncomputable section
namespace RA18.Half
variable {M N k : ℕ} {d a B : ℝ}

lemma count_pairs (S : Finset (Fin M × Bool)) :
    S.card + (miss S).card = M + (both S).card := by
  have h : S.card = ∑ i : Fin M, ∑ b : Bool, if (i,b) ∈ S then (1:ℕ) else 0 := by
    rw [← Fintype.sum_prod_type' (fun i b => if (i,b) ∈ S then (1:ℕ) else 0)]
    simp
  have hu : M = ∑ _ : Fin M, (1:ℕ) := by simp
  rw [h,miss,both,card_filter,card_filter,← sum_add_distrib]
  conv_rhs => lhs; rw [hu]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  by_cases ht : (i,true) ∈ S <;> by_cases hf : (i,false) ∈ S <;> simp [ht,hf]

private lemma positive {n : ℕ} (y : Fin n → ℝ) : 0 ≤ y ⬝ᵥ y :=
  sum_nonneg fun _ _ => mul_self_nonneg _

lemma contract (U : Frame (Fin M) k) (ho : ortho U) (u : Fin M → ℝ) :
    (Uᵀ *ᵥ u) ⬝ᵥ (Uᵀ *ᵥ u) ≤ u ⬝ᵥ u := by
  let v := Uᵀ *ᵥ u
  have h := positive (u - U *ᵥ v)
  have e : u ⬝ᵥ U *ᵥ v = v ⬝ᵥ v := by rw [dotProduct_mulVec,← mulVec_transpose]
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm (U *ᵥ v) u,
    norm_eq ho,e] at h
  change v ⬝ᵥ v ≤ _
  linarith

lemma one_group (U : Frame (Fin M) k) (u : Fin M → ℝ)
    (s : Finset (Fin M)) (hs : ∀ i, i ∉ s → u i = 0) :
    (Uᵀ *ᵥ u) ⬝ᵥ (Uᵀ *ᵥ u) ≤ (∑ i ∈ s, (U * Uᵀ) i i) * (u ⬝ᵥ u) := by
  have he : ∑ i ∈ s, (U * Uᵀ) i i = ∑ j, ∑ i ∈ s, (U i j)^2 := by
    simp only [Matrix.mul_apply,transpose_apply,sq]
    rw [sum_comm]
  rw [he, sum_mul]
  refine sum_le_sum fun j _ => ?_
  have hj : (Uᵀ *ᵥ u) j = ∑ i ∈ s, U i j * u i := by
    simp only [mulVec,dotProduct,transpose_apply]
    exact (sum_subset (subset_univ s) fun i _ hn => by rw [hs i hn,mul_zero]).symm
  rw [hj,←sq]
  exact (sum_mul_sq_le_sq_mul_sq s (fun i => U i j) u).trans
    (mul_le_mul_of_nonneg_left (by
      simp only [dotProduct,←sq]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)
      (sum_nonneg fun _ _ => sq_nonneg _))

private lemma raw (c : Fin M → ℝ) (g : Fin M → Fin N) (hg : groups c g d)
    (S : Finset (Fin M × Bool)) (y : Fin N → ℝ) (hy : ∀ i ∈ both S, y (g i) = 0) :
    ∃ u : Fin M → ℝ, (∀ p ∈ S, main c g u y p = 0) ∧
      (∀ i, y (g i) = 0 → u i = 0) ∧ u ⬝ᵥ u = d^2 * (y ⬝ᵥ y) := by
  let u := fun i => if (i,true) ∈ S then -(c i * y (g i)) else c i * y (g i)
  refine ⟨u,?_,fun i hi => by simp [u,hi],?_⟩
  · rintro ⟨i,b⟩ hp
    cases b
    · by_cases ht : (i,true) ∈ S
      · have hz := hy i (by simp [both,ht,hp])
        simp [main,u,hz]
      · simp [main,u,sgn,ht]
    · simp [main,u,sgn,hp]
  · unfold dotProduct
    rw [← sum_fiberwise univ g (fun i => u i * u i),mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← hg j,sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have hij := (mem_filter.mp hi).2
    simp only [u,hij]
    split <;> ring

private lemma all_copies (S : Finset (Fin M × Bool)) (v : Fin M → ℝ) :
    ∑ p ∈ S, (v p.1)^2 ≤ 2 * (v ⬝ᵥ v) := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
  rw [Fintype.sum_prod_type]
  simp [dotProduct,←sq,←mul_sum]

theorem cancel (U : Frame (Fin M) k) (ho : ortho U)
    (c : Fin M → ℝ) (hc : ∀ i, (U * Uᵀ) i i = (c i)^2)
    (g : Fin M → Fin N) (hg : groups c g d) (had : a^2+d^2 = 1)
    (S : Finset (Fin M × Bool)) (y z : Fin N → ℝ) (w : Fin k → ℝ)
    (hy : ∀ i ∈ both S, y (g i) = 0)
    (hc' : (∃ j, ∀ l, l ≠ j → y l = 0) ∨ a^2 * (y ⬝ᵥ y) ≤ d^2 * (z ⬝ᵥ z)) :
    ∃ x, Uᵀ *ᵥ x = 0 ∧
      a^2 * (∑ p ∈ S, (main c g x y p)^2) ≤
        2 * d^4 * (y ⬝ᵥ y + z ⬝ᵥ z + w ⬝ᵥ w) := by
  obtain ⟨u,hs,hsupp,hu⟩ := raw c g hg S y hy
  let v := Uᵀ *ᵥ u
  let x := u - U *ᵥ v
  refine ⟨x,by unfold x; rw [mulVec_sub,mulVec_mulVec,show Uᵀ*U = 1 from ho,one_mulVec]; exact sub_self _,?_⟩
  have hey : (y ⬝ᵥ y) ≤ y ⬝ᵥ y + z ⬝ᵥ z + w ⬝ᵥ w := by
    linarith only [positive z,positive w]
  have hez : (z ⬝ᵥ z) ≤ y ⬝ᵥ y + z ⬝ᵥ z + w ⬝ᵥ w := by
    linarith only [positive y,positive w]
  have hv : a^2 * (v ⬝ᵥ v) ≤ d^4 * (y ⬝ᵥ y + z ⬝ᵥ z + w ⬝ᵥ w) := by
    rcases hc' with ⟨j,hj⟩|hh
    · have h := one_group U u (univ.filter (fun i => g i = j)) (fun i hi =>
        hsupp i (hj _ (by simpa using hi)))
      simp_rw [hc,hg j,hu] at h
      calc
        _ ≤ v ⬝ᵥ v := mul_le_of_le_one_left (positive _) (by nlinarith)
        _ ≤ d^2 * (d^2 * (y ⬝ᵥ y)) := h
        _ = d^4 * (y ⬝ᵥ y) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hey (by positivity)
    · calc
        _ ≤ a^2 * (u ⬝ᵥ u) := mul_le_mul_of_nonneg_left (contract U ho _) (sq_nonneg _)
        _ = d^2 * (a^2 * (y ⬝ᵥ y)) := by rw [hu]; ring
        _ ≤ d^2 * (d^2 * (z ⬝ᵥ z)) := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
        _ = d^4 * (z ⬝ᵥ z) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hez (by positivity)
  have he : (∑ p ∈ S, (main c g x y p)^2) = ∑ p ∈ S, ((U *ᵥ v) p.1)^2 := by
    refine sum_congr rfl fun p hp => ?_
    have e : main c g x y p = -((U *ᵥ v) p.1) := by
      have hm := hs p hp
      unfold main at *
      simp only [x,Pi.sub_apply]
      linarith only [hm]
    rw [e,neg_sq]
  rw [he]
  have h2 := all_copies S (U *ᵥ v)
  rw [norm_eq ho] at h2
  exact (mul_le_mul_of_nonneg_left h2 (sq_nonneg a)).trans (by linarith only [hv])

#print axioms cancel
end RA18.Half

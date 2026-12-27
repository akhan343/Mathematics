module
public import RA18.SpinBeyondGram
@[expose] public section
/-! A good triple in a near-icosahedral configuration. -/
noncomputable section
open Matrix Finset
namespace RA18.Fourth.Spin.Sharp
set_option maxHeartbeats 1800000
variable {ι : Type} [Fintype ι]


private lemma low_pair (w : ι → ℝ) (hw : ∑ i, w i = 9) (h6 : Fintype.card ι = 6) :
    ∃ i j, i ≠ j ∧ w i + w j ≤ 3 := by
  classical
  by_contra! h
  have hi (i : ι) : 3/2 < w i := by
    have he : #(univ.erase i) = 5 := by rw [card_erase_of_mem (mem_univ i),card_univ,h6]
    have hp : (univ.erase i).Nonempty := card_pos.mp (by rw [he]; decide)
    have hs := sum_lt_sum_of_nonempty hp
      (fun j hj => h i j (mem_erase.mp hj).1.symm)
    rw [sum_add_distrib,sum_erase_eq_sub (f := w) (mem_univ i),hw] at hs
    norm_num [he] at hs
    linarith only [hs]
  have h0 := sum_lt_sum_of_nonempty
    (show (univ : Finset ι).Nonempty from card_pos.mp (by rw [card_univ,h6]; decide))
    (fun i _ => hi i)
  norm_num [hw,h6] at h0

private lemma cross (A : Frame ι 3) (d : ι → ℝ) (hb : Balanced A d) (v w : J → ℝ) :
    ∑ i, d i * (A i ⬝ᵥ A i) * (A i ⬝ᵥ v) * (A i ⬝ᵥ w) = 3*(v ⬝ᵥ w) := by
  have h := gram_energy A d hb (v+w)
  simp only [dotProduct_add,add_dotProduct,dotProduct_comm w v,add_sq,mul_add,
    sum_add_distrib,gram_energy A d hb] at h
  have he (i : ι) : d i * (A i ⬝ᵥ A i) * (2 * (A i ⬝ᵥ v) * (A i ⬝ᵥ w)) =
      2 * (d i * (A i ⬝ᵥ A i) * (A i ⬝ᵥ v) * (A i ⬝ᵥ w)) := by ring
  simp_rw [he,← mul_sum] at h
  linarith only [h]

theorem positive_triangle (A : Frame ι 3) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hb : Balanced A d) (h6 : Fintype.card ι = 6) (hl : ∀ i, 57/20 ≤ A i ⬝ᵥ A i)
    (hp : ∀ i j, i ≠ j → 11/10 ≤ |A i ⬝ᵥ A j| ∧ |A i ⬝ᵥ A j| ≤ 8/5) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      0 < (A i ⬝ᵥ A j) * (A i ⬝ᵥ A k) * (A j ⬝ᵥ A k) := by
  classical
  have hn (i j) (h : i ≠ j) : (A i ⬝ᵥ A j) ≠ 0 := by
    have hs := (hp i j h).1
    intro hf
    norm_num [hf] at hs
  obtain ⟨i,j,hij,hs⟩ := low_pair (fun k => d k * (A k ⬝ᵥ A k)^2)
    (square_total A d hb) h6
  let S := (univ.erase i).erase j
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  have hS : S.Nonempty := card_pos.mp (by
    unfold S
    rw [card_erase_of_mem hj,card_erase_of_mem (mem_univ i),card_univ,h6]
    decide)
  let f := fun k => d k * (A k ⬝ᵥ A k) * (A k ⬝ᵥ A i) * (A k ⬝ᵥ A j)
  have ht : 0 ≤ ∑ k ∈ S, f k * (A i ⬝ᵥ A j) := by
    unfold S
    rw [← sum_mul,sum_erase_eq_sub hj,sum_erase_eq_sub (mem_univ i)]
    unfold f
    rw [cross A d hb,dotProduct_comm (A j) (A i)]
    linarith only [mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg (A i ⬝ᵥ A j))]
  by_contra! h
  have hneg (k) (hk : k ∈ S) : f k * (A i ⬝ᵥ A j) < 0 := by
    obtain ⟨hjk,hik⟩ := mem_erase.mp hk
    have h₁ := (mem_erase.mp hik).1.symm
    have h₂ := hjk.symm
    have h₃ := lt_of_le_of_ne (h i j k hij h₁ h₂)
      (mul_ne_zero (mul_ne_zero (hn i j hij) (hn i k h₁)) (hn j k h₂))
    have h₄ := mul_neg_of_pos_of_neg
      (mul_pos (hd k) (show 0 < A k ⬝ᵥ A k by linarith only [hl k])) h₃
    unfold f
    rw [dotProduct_comm (A k) (A i),dotProduct_comm (A k) (A j)]
    linarith only [h₄]
  exact ht.not_gt (sum_neg hneg hS)

private lemma edge (p x y : ℝ) (hp : 11/10 ≤ p ∧ p ≤ 8/5) :
    2*p*x*y ≥ 2*(27/20)*x*y - (x^2+y^2)/4 := by
  rcases le_total 0 (x*y) with h|h
  · linarith only [mul_le_mul_of_nonneg_right hp.1 h,sq_nonneg (x-y)]
  · linarith only [mul_le_mul_of_nonpos_right hp.2 h,sq_nonneg (x+y)]

private lemma positive_floor (p q r x y z : ℝ)
    (hp : 11/10 ≤ p ∧ p ≤ 8/5) (hq : 11/10 ≤ q ∧ q ≤ 8/5)
    (hr : 11/10 ≤ r ∧ r ≤ 8/5) :
    x^2 + y^2 + z^2 ≤
      57/20 * (x^2 + y^2 + z^2) + 2*p*x*y + 2*q*x*z + 2*r*y*z := by
  linarith only [edge p x y hp,edge q x z hq,edge r y z hr,sq_nonneg (x+y+z)]

private lemma triple_floor (a b c p q r x y z : ℝ)
    (ha : 57/20 ≤ a) (hb : 57/20 ≤ b) (hc : 57/20 ≤ c)
    (hp : 11/10 ≤ |p| ∧ |p| ≤ 8/5) (hq : 11/10 ≤ |q| ∧ |q| ≤ 8/5)
    (hr : 11/10 ≤ |r| ∧ |r| ≤ 8/5) (ht : 0 < p*q*r) :
    x^2 + y^2 + z^2 ≤ a*x^2 + b*y^2 + c*z^2 + 2*p*x*y + 2*q*x*z + 2*r*y*z := by
  have H := fun u v => positive_floor _ _ _ x u v hp hq hr
  have H' : x^2 + y^2 + z^2 ≤
      57/20 * (x^2 + y^2 + z^2) + 2*p*x*y + 2*q*x*z + 2*r*y*z := by
    rcases le_total 0 p with hp|hp <;> rcases le_total 0 q with hq|hq
    · have hr := pos_of_mul_pos_right ht (mul_nonneg hp hq)
      simpa only [abs_of_nonneg hp,abs_of_nonneg hq,abs_of_pos hr] using H y z
    · have hr := neg_of_mul_pos_right ht (mul_nonpos_of_nonneg_of_nonpos hp hq)
      rw [abs_of_nonneg hp,abs_of_nonpos hq,abs_of_neg hr] at H
      linarith only [H y (-z)]
    · have hr := neg_of_mul_pos_right ht (mul_nonpos_of_nonpos_of_nonneg hp hq)
      rw [abs_of_nonpos hp,abs_of_nonneg hq,abs_of_neg hr] at H
      linarith only [H (-y) z]
    · have hr := pos_of_mul_pos_right ht (mul_nonneg_of_nonpos_of_nonpos hp hq)
      rw [abs_of_nonpos hp,abs_of_nonpos hq,abs_of_pos hr] at H
      linarith only [H (-y) (-z)]
  linarith only [H',mul_le_mul_of_nonneg_right ha (sq_nonneg x),
    mul_le_mul_of_nonneg_right hb (sq_nonneg y),mul_le_mul_of_nonneg_right hc (sq_nonneg z)]

private lemma gram_floor (B : Mat)
    (h₀ : 57/20 ≤ B 0 ⬝ᵥ B 0) (h₁ : 57/20 ≤ B 1 ⬝ᵥ B 1)
    (h₂ : 57/20 ≤ B 2 ⬝ᵥ B 2)
    (hp : 11/10 ≤ |B 0 ⬝ᵥ B 1| ∧ |B 0 ⬝ᵥ B 1| ≤ 8/5)
    (hq : 11/10 ≤ |B 0 ⬝ᵥ B 2| ∧ |B 0 ⬝ᵥ B 2| ≤ 8/5)
    (hr : 11/10 ≤ |B 1 ⬝ᵥ B 2| ∧ |B 1 ⬝ᵥ B 2| ≤ 8/5)
    (ht : 0 < (B 0 ⬝ᵥ B 1)*(B 0 ⬝ᵥ B 2)*(B 1 ⬝ᵥ B 2)) :
    floorAt 1 B := by
  suffices h : floorAt 1 Bᵀ by simpa using floor_transpose h
  intro y
  have he : ((Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y)) = y ⬝ᵥ ((B * Bᵀ) *ᵥ y) := by
    rw [← mulVec_mulVec,dotProduct_mulVec y B,← mulVec_transpose]
  rw [Nat.cast_one,one_mul,he]
  have he' (i j) : (B * Bᵀ) i j = B i ⬝ᵥ B j := rfl
  have hv := triple_floor _ _ _ _ _ _ (y 0) (y 1) (y 2) h₀ h₁ h₂ hp hq hr ht
  simp only [mulVec,dotProduct,Fin.sum_univ_three]
  simp only [he',dotProduct_comm (B 1) (B 0),dotProduct_comm (B 2) (B 0),
    dotProduct_comm (B 2) (B 1)]
  linarith only [hv]

open RA18.Contact

theorem well_conditioned (A : Frame ι 3) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hs : ∑ i, d i = 1) (hb : Balanced A d) (h6 : Fintype.card ι = 6)
    (hx : 1 - xx (R A d) ≤ 1/7000) (hv : var (T A d) ≤ 1/800) :
    ∃ S : Choice ι 3, ∀ v, v ⬝ᵥ v ≤ sample A S.val v := by
  classical
  obtain ⟨hl,hp⟩ := entry_bounds A d hd hs hb h6 hx hv
  obtain ⟨i,j,k,hij,hik,hjk,ht⟩ := positive_triangle A d hd hb h6 hl hp
  let B : Mat := Matrix.of ![A i,A j,A k]
  have hB := gram_floor B (hl i) (hl j) (hl k) (hp i j hij) (hp i k hik) (hp j k hjk) ht
  have hi : i ∉ ({j,k} : Finset ι) := by simp [hij,hik]
  have hj : j ∉ ({k} : Finset ι) := by simp [hjk]
  have hc : #({i,j,k} : Finset ι) = 3 := by simp [hi,hj]
  refine ⟨⟨{i,j,k},hc⟩,fun v => (hB v).trans_eq ?_⟩
  rw [Nat.cast_one,one_mul,sample,sum_insert hi,sum_insert hj,sum_singleton]
  change (∑ i, ((B *ᵥ v) i) * ((B *ᵥ v) i)) = _
  rw [Fin.sum_univ_three,add_assoc]
  simp only [sq]
  rfl

theorem impossible (A : Frame ι 3) (d w : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hs : ∑ i, d i = 1) (hb : Balanced A d) (h6 : Fintype.card ι = 6)
    (hx : 1 - xx (R A d) ≤ 1/7000) (hv : var (T A d) ≤ 1/800)
    (he : ∀ i, mass w * d i = w i) (hm : mass w ≤ 61/67) (hf : Feasible A w) :
    False := by
  have hl := (entry_bounds A d hd hs hb h6 hx hv).1
  obtain ⟨S,hS⟩ := well_conditioned A d hd hs hb h6 hx hv
  obtain ⟨v,hv,hv'⟩ := hf.2.2 S
  have hu : Contact.cost A w v ≤ (61/67) / (57/20) * (3*(v ⬝ᵥ v)) := by
    rw [← gram_energy A d hb v,mul_sum]
    refine sum_le_sum fun i _ => ?_
    change w i * (A i ⬝ᵥ v)^2 ≤ _
    rw [← he i]
    linarith only [mul_le_mul_of_nonneg_right hm (mul_nonneg (hd i).le (sq_nonneg (A i ⬝ᵥ v))),
      mul_le_mul_of_nonneg_right (hl i) (mul_nonneg (hd i).le (sq_nonneg (A i ⬝ᵥ v)))]
  linarith only [hu,hv',hS v,self_pos hv]

#print axioms positive_triangle
#print axioms well_conditioned
#print axioms impossible
end RA18.Fourth.Spin.Sharp

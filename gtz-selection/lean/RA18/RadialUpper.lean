module
public import RA18.Radial
public import RA18.Nuclear
@[expose] public section
/-! Counting row sets at fixed exchange distance gives the upper
determinant estimate around a volume maximizer. -/
open Matrix Finset Real
noncomputable section
namespace RA18.Radial

variable {n r : ℕ}

private lemma shell_card (B : Finset (Fin n)) (hB : B.card = r) (j : ℕ) :
    ((powersetCard r univ).filter fun S => (S \ B).card = j).card ≤
      ((n-r).choose j) * (r.choose j) := by
  have he : ((powersetCard j (univ \ B)) ×ˢ (powersetCard j B)).card =
      ((n-r).choose j) * (r.choose j) := by
    rw [card_product,card_powersetCard,card_powersetCard,card_sdiff_of_subset (subset_univ _),
      hB,card_univ,Fintype.card_fin]
  rw [← he]
  apply card_le_card_of_injOn fun S => (S \ B, B \ S)
  · intro S hS
    obtain ⟨hc,hd⟩ := mem_filter.mp hS
    have hs := (mem_powersetCard.mp hc).2
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨fun i hi => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩,hd⟩,
      mem_powersetCard.mpr ⟨sdiff_subset, (card_sdiff_comm (hB.trans hs.symm)).trans hd⟩⟩
  intro S _ T _ h
  have hx : S \ B = T \ B := congrArg Prod.fst h
  have hy : B \ S = B \ T := congrArg Prod.snd h
  ext i
  have ha := Finset.ext_iff.mp hx i
  have hb := Finset.ext_iff.mp hy i
  simp only [mem_sdiff] at ha hb
  tauto

private lemma max_weight (U : Frame (Fin n) r) (e : Fin r ↪ Fin n) (he : (rows U e).det ≠ 0)
    (hm : ∀ f : Fin r ↪ Fin n, (rows U f).det ^ 2 ≤ (rows U e).det ^ 2)
    (S : Finset (Fin n)) (hS : S.card = r) :
    weight (U * (rows U e)⁻¹) S ≤ 1 := by
  let f : Fin r ↪ Fin n := (equivFinOfCardEq hS).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hs : univ.map f = S := by
    ext i
    rw [mem_map]
    constructor
    · rintro ⟨j,_,rfl⟩
      exact ((equivFinOfCardEq hS).symm j).property
    intro hi
    exact ⟨equivFinOfCardEq hS ⟨i,hi⟩,mem_univ _,by simp [f]⟩
  rw [← hs,weight_map]
  change (rows U f * (rows U e)⁻¹).det ^ 2 ≤ 1
  rw [det_mul,det_nonsing_inv,Ring.inverse_eq_inv,mul_pow,inv_pow,← div_eq_mul_inv,
      div_le_iff₀ (sq_pos_of_ne_zero he),one_mul]
  exact hm f

def size (n r : ℕ) := √((n-r:ℕ) * (r:ℝ))

lemma size_nn (n r : ℕ) : 0 ≤ size n r := sqrt_nonneg _

private lemma degree_sum (A : Frame (Fin n) r) (B : Finset (Fin n)) (hB : B.card = r)
    (hm : ∀ S : Finset (Fin n), S.card = r → weight A S ≤ 1)
    (t : ℝ) (j : ℕ) :
    (∑ S ∈ powersetCard r univ with (S \ B).card = j,
      (t^2) ^ (S \ B).card * weight A S) ≤ ((t*size n r)^j/(Nat.factorial j:ℝ))^2 := by
  refine (sum_le_card_nsmul _ _ ((t^2)^j) fun S hS => ?_).trans ?_
  · obtain ⟨hc,hd⟩ := mem_filter.mp hS
    rw [hd]
    exact mul_le_of_le_one_right (by positivity) (hm _ (mem_powersetCard.mp hc).2)
  rw [nsmul_eq_mul]
  have hcard : ((((powersetCard r univ).filter fun S => (S \ B).card = j).card:ℕ):ℝ) ≤
      (((n-r).choose j:ℕ):ℝ) * ((r.choose j:ℕ):ℝ) := by exact_mod_cast shell_card B hB j
  refine (mul_le_mul_of_nonneg_right (hcard.trans (mul_le_mul
    (Nat.choose_le_pow_div j (n-r)) (Nat.choose_le_pow_div j r)
    (by positivity) (by positivity))) (show 0 ≤ (t^2)^j by positivity)).trans ?_
  apply le_of_eq
  rw [div_pow,pow_right_comm (t * size n r),mul_pow,
      show (size n r)^2 = ((n-r:ℕ):ℝ)*r from sq_sqrt (by positivity),mul_pow,mul_pow]
  ring

theorem max_upper (U : Frame (Fin n) r) (e : Fin r ↪ Fin n) (he : (rows U e).det ≠ 0)
    (hm : ∀ f : Fin r ↪ Fin n, (rows U f).det ^ 2 ≤ (rows U e).det ^ 2)
    (t : ℝ) (ht : 0 ≤ t) :
    (1 + (t^2) • outsideGram U e).det ≤ Real.exp (2*t*size n r) := by
  let A := U * (rows U e)⁻¹
  let B := univ.map e
  have hc : B.card = r := by simp [B]
  have ha : rows A e = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr he)
  have hg : Volume.realGram A B = 1 := by rw [gram_map,ha,transpose_one,Matrix.one_mul]
  have hi (S : Finset (Fin n)) (hS : S ∈ powersetCard r univ) :
      (S \ B).card ∈ range (r+1) := by
    rw [mem_range]
    exact Nat.lt_succ_of_le ((card_le_card sdiff_subset).trans (mem_powersetCard.mp hS).2.le)
  rw [outsideGram,generating A B hg,← sum_fiberwise_of_maps_to (g := fun S => (S \ B).card) hi]
  have hz : 0 ≤ t * size n r := mul_nonneg ht (size_nn _ _)
  refine (sum_le_sum fun j _ => degree_sum A B hc (max_weight U e he hm) t j).trans ?_
  refine (sum_sq_le_sq_sum_of_nonneg (fun j _ => by positivity)).trans ?_
  have h := pow_le_pow_left₀ (show 0 ≤ ∑ j ∈ range (r+1),
    (t*size n r)^j / (Nat.factorial j:ℝ) from sum_nonneg fun _ _ => by positivity)
    (Real.sum_le_exp_of_nonneg hz _) 2
  rw [show 2*t*size n r = t*size n r + t*size n r by ring,Real.exp_add,← sq]
  exact h

#print axioms max_upper
end RA18.Radial

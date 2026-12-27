module
public import RA18.Sampling
@[expose] public section

/-! An affine bound on squared inverse norms, uniform in the parent. -/
open Finset Module
noncomputable section
namespace RA18
variable {ι : Type} [Fintype ι] {E F : Space ι} {u v : ι → ℝ}

lemma energy_pos (hx : u ≠ 0) : 0 < energy u := by
  obtain ⟨i,hi⟩ := has_coord hx
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩

lemma on_sample (s : Split E F) (hu : u ∈ E) (hv : Elementary F v) (hn : u ⬝ᵥ v ≠ 0) :
    ∃ T : Finset ι, T.card ≤ finrank ℝ E ∧ supp v ⊆ T ∧
      ∃ K : ℝ, 0 < K ∧ ∀ w ∈ E, energy w ≤ K * ∑ i ∈ T, (w i)^2 := by
  have hneeded : needed E (supp v) := by
    intro f hf ho
    have hz : s.L f = 0 := by
      have hh := s.orth f
      rw [dotProduct_sub,dotProduct_comm (s.L f) f,ho _ (s.left _),sub_zero] at hh
      exact dotProduct_self_eq_zero.mp hh
    have hF := s.right f
    rw [hz,zero_sub,neg_mem_iff] at hF
    obtain ⟨i,hi⟩ := has_coord hv.2.1
    have eq := cut hv _ hF hf i hi
    have hh := ho u hu
    rw [dotProduct_comm,eq,dotProduct_smul,smul_eq_mul] at hh
    rw [eq,(mul_eq_zero.mp hh).resolve_right hn,zero_smul]
  obtain ⟨T,hT,_,hc,hs⟩ := trim (s := univ)
    (fun x _ hx => funext fun i => hx i (mem_univ _)) hneeded (subset_univ _)
  exact ⟨T,hc,hT,norm_control T hs⟩

lemma energy_smul (a : ℝ) (x : ι → ℝ) : energy (a • x) = a^2 * energy x := by
  simp only [energy,Pi.smul_apply,smul_eq_mul,mul_pow,mul_sum]

lemma energy_split (x y : ι → ℝ) {c K : ℝ} (hc : 0 < c) (hk : 0 < K) :
    energy x ≤ (c+K) * (energy (x-y)/K + energy y/c) := by
  simp only [energy,sum_div,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Pi.sub_apply]
  field_simp
  nlinarith [sq_nonneg (c * (x i - y i) - K * y i)]

def score (v w : ι → ℝ) := (w ⬝ᵥ v)^2 / energy v

lemma score_le {T : Finset ι} (ht : supp v ⊆ T) (hv : v ≠ 0) (w : ι → ℝ) :
    score v w ≤ ∑ i ∈ T, (w i)^2 := by
  apply (div_le_iff₀ (energy_pos hv)).mpr
  have hz i (hi : i ∉ T) : v i = 0 := by
    by_contra hp
    exact hi (ht (memsupp.mpr hp))
  have heq : w ⬝ᵥ v = ∑ i ∈ T, w i * v i :=
    (sum_subset (subset_univ T) fun i _ hi => by rw [hz i hi,mul_zero]).symm
  have he : energy v = ∑ i ∈ T, (v i)^2 :=
    (sum_subset (subset_univ T) fun i _ hi => by simp [hz i hi]).symm
  rw [heq,he]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

lemma principal_cost (hv : v ≠ 0) (hn : u ⬝ᵥ v ≠ 0)
    (h : energy u * energy v ≤ (Fintype.card ι:ℝ) * (u ⬝ᵥ v)^2) (w : ι → ℝ) :
    energy (((w ⬝ᵥ v) / (u ⬝ᵥ v)) • u) ≤ (Fintype.card ι:ℝ) * score v w := by
  rw [energy_smul,div_pow,score]
  have hp := energy_pos hv
  field_simp
  rw [div_le_iff₀ (sq_pos_of_ne_zero hn)]
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (w ⬝ᵥ v))]

/-- Two local choices with a common direction that reads out the parent signal.
All constants and sets depend only on the fixed block. -/
theorem block_pair (s : Split E F) :
    ∃ (v : ι → ℝ) (S T : Finset ι) (K L : ℝ),
      v ∈ F ∧ v ≠ 0 ∧ (∃ u ∈ E, u ⬝ᵥ v ≠ 0) ∧
      S.card+1 ≤ finrank ℝ E ∧ T.card ≤ finrank ℝ E ∧ 0 < K ∧ 0 < L ∧
      ∀ w ∈ E, score v w ≤ (∑ i ∈ T, (w i)^2) ∧
        energy w ≤ L * (∑ i ∈ T, (w i)^2) ∧
        ∀ b : ℝ, 0 < b → energy w ≤
          ((Fintype.card ι:ℝ)*b+K) * ((∑ i ∈ S, (w i)^2) + score v w / b) := by
  obtain ⟨u,v,hu,hv,_,h⟩ := elementary_correlation s
  have hp := (mul_pos (energy_pos hu.2.1) (energy_pos hv.2.1)).trans_le h
  have hn : u ⬝ᵥ v ≠ 0 := fun he => by simp [he] at hp
  have hm : 0 < (Fintype.card ι:ℝ) := pos_of_mul_pos_left hp (sq_nonneg _)
  obtain ⟨S,hS,K,hK,hs⟩ := off_sample hu hn
  obtain ⟨T,hT,ht,L,hL,hon⟩ := on_sample s hu.1 hv hn
  refine ⟨v,S,T,K,L,hv.1,hv.2.1,⟨u,hu.1,hn⟩,hS,hT,hK,hL,fun w hw =>
    ⟨score_le ht hv.2.1 w,hon _ hw,fun b hb => ?_⟩⟩
  have hm' := mul_pos hm hb
  apply le_trans (energy_split w (((w ⬝ᵥ v)/(u ⬝ᵥ v)) • u) hm' hK)
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (add_pos hm' hK).le
  · rw [div_le_iff₀ hK,mul_comm]
    exact hs w hw
  · rw [div_le_iff₀ hm',mul_comm,mul_assoc,mul_div_cancel₀ _ hb.ne']
    exact principal_cost hv.2.1 hn h w

end RA18

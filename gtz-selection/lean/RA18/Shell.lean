module
public import RA18.FlagVarRoots
@[expose] public section
/-! Spectral comparison with a prescribed exchange distance.
The distribution used in this module is uniform on a shell. -/
open Matrix Finset Complex Polynomial
noncomputable section
namespace RA18.Volume.Shell
variable {ι : Type} [DecidableEq ι] {r : ℕ}

omit [DecidableEq ι] in
theorem elementary (s : Finset ι) (y : ι → ℂ) (hy : ∀ i, Upper (y i))
    {k : ℕ} (hk : k ≤ s.card) :
    ∑ S ∈ powersetCard k s, ∏ i ∈ S, y i ≠ 0 := by
  let p : ℂ[X] := ∏ i ∈ s, (1 + C (y i) * X)
  have hc (j : ℕ) : p.coeff j = ∑ S ∈ powersetCard j s, ∏ i ∈ S, y i := by
    unfold p
    rw [prod_one_add,finsetSum_coeff]
    have eq : powersetCard j s = s.powerset.filter (fun S => j = S.card) := by
      ext S
      simp [eq_comm]
    rw [eq,sum_filter]
    refine sum_congr rfl ?_
    intro S _
    rw [prod_mul_distrib,prod_const,← map_prod,coeff_C_mul_X_pow]
  have hn (i : ι) : y i ≠ 0 := by
    intro he
    have hi := hy i
    simp [Upper,he] at hi
  have ht : p.coeff s.card ≠ 0 := by
    rw [hc,powersetCard_self,sum_singleton]
    exact prod_ne_zero_iff.mpr fun i _ => hn i
  rw [← hc]
  apply FlagVar.rooted_coeff _ _ (hk.trans (le_natDegree_of_ne_zero ht))
  intro z hz
  simp only [p,eval_prod,eval_add,eval_one,eval_mul,eval_C,eval_X]
  apply prod_ne_zero_iff.mpr
  intro i _ he
  have heq : z = -(y i)⁻¹ := by
    apply mul_left_cancel₀ (hn i)
    rw [mul_neg,mul_inv_cancel₀ (hn i)]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact he)
  rw [heq,neg_im,inv_im,neg_div,neg_neg] at hz
  exact (div_pos (hy i) (normSq_pos.mpr (hn i))).not_ge hz

def mass (B : Finset ι) (j : ℕ) (S : Finset ι) : ℝ :=
  if (S \ B).card = j then 1 else 0

lemma size (S B : Finset ι) :
    (S \ B).card + (S ∩ B).card = S.card := by
  rw [← card_union_of_disjoint,sdiff_union_inter]
  exact disjoint_left.mpr fun i hi hk => (mem_sdiff.mp hi).2 (mem_inter.mp hk).2

lemma inside (S B s : Finset ι) (hs : S ⊆ s) : S ∩ B ⊆ s ∩ B :=
  fun _ hi => mem_inter.mpr ⟨hs (mem_inter.mp hi).1,(mem_inter.mp hi).2⟩

lemma outside (S B s : Finset ι) (hs : S ⊆ s) : S \ B ⊆ s \ B :=
  fun _ hi => mem_sdiff.mpr ⟨hs (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩

lemma split (B s : Finset ι) {j : ℕ} (hj : j ≤ r) (f : Finset ι → ℂ) :
    ∑ S ∈ powersetCard r s with (S \ B).card = j, f S =
      ∑ p ∈ (powersetCard j (s \ B)) ×ˢ (powersetCard (r-j) (s ∩ B)), f (p.1 ∪ p.2) := by
  have hh (p : Finset ι × Finset ι)
      (hp : p ∈ (powersetCard j (s \ B)) ×ˢ (powersetCard (r-j) (s ∩ B))) :
      ((p.1 ∪ p.2) \ B = p.1) ∧ ((p.1 ∪ p.2) ∩ B = p.2) ∧
        (p.1 ∪ p.2 ⊆ s) ∧ Disjoint p.1 p.2 := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    have hm := (mem_powersetCard.mp h₁).1
    have hn := (mem_powersetCard.mp h₂).1
    change ∀ ⦃i⦄, i ∈ p.1 → i ∈ s \ B at hm
    change ∀ ⦃i⦄, i ∈ p.2 → i ∈ s ∩ B at hn
    simp only [mem_sdiff,mem_inter] at hm hn
    refine ⟨?_,?_,?_,?_⟩
    · ext i
      simp only [mem_sdiff,mem_union]
      grind
    · ext i
      simp only [mem_inter,mem_union]
      grind
    · intro i hi
      rw [mem_union] at hi
      grind
    exact disjoint_left.mpr fun i hi hk => (hm hi).2 (hn hk).2
  refine sum_bij' (fun S _ => (S \ B,S ∩ B)) (fun p _ => p.1 ∪ p.2) ?_ ?_
    (fun S _ => sdiff_union_inter S B) (fun p hp => Prod.ext (hh p hp).1 (hh p hp).2.1)
    (fun S _ => by rw [sdiff_union_inter])
  · intro S hs
    obtain ⟨h,hj'⟩ := mem_filter.mp hs
    obtain ⟨hS,hr⟩ := mem_powersetCard.mp h
    have := size S B
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨outside _ _ _ hS,hj'⟩,
        mem_powersetCard.mpr ⟨inside _ _ _ hS,by dsimp; omega⟩⟩
  intro p hp
  obtain ⟨he,_,hs,hd⟩ := hh p hp
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  have h := (mem_powersetCard.mp h₁).2
  have h' := (mem_powersetCard.mp h₂).2
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs,by rw [card_union_of_disjoint hd,h,h'];omega⟩,
    by rw [he,h]⟩

lemma hereditary (B : Finset ι) (j : ℕ) : Hereditary r (mass B j) := by
  rintro s ⟨S,hS,hj⟩ y hy
  have he : (S \ B).card = j := by
    by_contra h
    simp [mass,h] at hj
  obtain ⟨hin,hcard⟩ := mem_powersetCard.mp hS
  have hz := size S B
  have hj' : j ≤ r := by omega
  have ho := elementary (s \ B) y hy (k:=j)
    (by rw [← he]; exact card_le_card (outside _ _ _ hin))
  have hi := elementary (s ∩ B) y hy (k:=r-j)
    (by rw [show r-j = (S ∩ B).card by omega]; exact card_le_card (inside _ _ _ hin))
  convert mul_ne_zero ho hi using 1
  simp only [mass,apply_ite Complex.ofReal,ofReal_one,ofReal_zero,ite_mul,zero_mul,one_mul]
  rw [← sum_filter,split B s hj',sum_product,sum_mul]
  apply sum_congr rfl
  intro U hu
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro V hv
  rw [prod_union]
  exact disjoint_left.mpr fun i hi hk =>
    (mem_sdiff.mp ((mem_powersetCard.mp hu).1 hi)).2
      (mem_inter.mp ((mem_powersetCard.mp hv).1 hk)).2

variable [Fintype ι]

def overlap (U : Frame ι r) (S : Finset ι) (k : ℕ) : ℝ :=
  ∑ T ∈ powersetCard r univ, (realGram U T).det * ((S ∩ T).card.choose k : ℝ)

theorem minors_overlap (U : Frame ι r) (ho : ortho U) (S : Finset ι) (k : ℕ) :
    ∑ J ∈ powersetCard k S, (rowGram U J).det = overlap U S k := by
  have he : ∑ i, (1 : ℝ) • vecMulVec (U i) (U i) = 1 := by
    simp only [one_smul]
    rw [← (show Uᵀ * U = 1 from ho)]
    ext a b
    simp [Matrix.mul_apply,Matrix.sum_apply,vecMulVec]
  have h (J : Finset ι) : (rowGram U J).det =
      ∑ T ∈ powersetCard r univ, if J ⊆ T then (realGram U T).det else 0 := by
    simpa [sum_filter,pmass] using (pmass_marginal U (fun _ => 1) he J).symm
  simp_rw [h]
  rw [sum_comm,overlap]
  refine sum_congr rfl fun T _ => ?_
  rw [← sum_filter]
  have H : (powersetCard k S).filter (· ⊆ T) = powersetCard k (S ∩ T) := by
    ext J
    simp only [mem_filter,mem_powersetCard,subset_inter_iff]
    tauto
  rw [H,sum_const,card_powersetCard,nsmul_eq_mul,mul_comm]

theorem point (U : Frame ι r) (ho : ortho U) (S : Finset ι) (x : ℝ) :
    (sample U S x).re = ∑ k ∈ range (r+1), (-x)^(r-k) * overlap U S k := by
  have H (k : ℕ) :
      ∑ J ∈ powersetCard k S, ((rowGram U J).det : ℂ) = ↑(overlap U S k) := by
    rw [← minors_overlap U ho]
    simp
  rw [sample_expansion]
  simp_rw [H, ← ofReal_neg,← ofReal_pow,← ofReal_mul]
  rw [← ofReal_sum,ofReal_re]

def sumAt (U : Frame ι r) (B : Finset ι) (j : ℕ) (x : ℝ) : ℝ :=
  ∑ S ∈ powersetCard r univ with (S \ B).card = j,
    ∑ k ∈ range (r+1), (-x)^(r-k) * overlap U S k

theorem sample_eq (U : Frame ι r) (ho : ortho U) (B : Finset ι) (j : ℕ) (x : ℝ) :
    (avg U (powersetCard r univ) (mass B j) x).re = sumAt U B j x := by
  rw [sumAt,sum_filter,avg,re_sum]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : (S \ B).card = j <;> simp [mass,h,point U ho]

theorem exact_distance (U : Frame ι r) (ho : ortho U) (B : Finset ι) (j : ℕ)
    (t : ℝ) (ht : 0 ≤ t) (hp : ∀ x ∈ Set.Icc (0:ℝ) t, 0 < sumAt U B j x) :
    ∃ S : Finset ι, S.card = r ∧ (S \ B).card = j ∧
      (realGram U S - t • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  have hh : ∀ x ∈ Set.Icc (-1:ℝ) t,
      0 < (avg U (powersetCard r univ) (mass B j) x).re := by
    intro x hx
    rcases le_or_gt 0 x with h|h
    · rw [sample_eq U ho]
      exact hp x ⟨h,hx.2⟩
    have hp0 := hp 0 ⟨le_rfl,ht⟩
    rw [← sample_eq U ho] at hp0
    have hn (S : Finset ι) : 0 ≤ mass B j S := by unfold mass; split <;> norm_num
    obtain ⟨S,hS,hs⟩ := support U _ _ hn 0 hp0
    have pos (T : Finset ι) : 0 < (sample U T x).re := by
      rw [sample_real,ofReal_re,sub_eq_add_neg,← neg_smul]
      exact (Matrix.PosDef.posSemidef_add (gram_psd U T) (Matrix.PosDef.one.smul (neg_pos.mpr h))).det_pos
    simp only [avg,re_sum,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    exact sum_pos' (fun T _ => mul_nonneg (hn T) (pos T).le) ⟨S,hS,mul_pos hs (pos S)⟩
  obtain ⟨S,hS,hs,hg⟩ := delete U (mass B j) (fun S => by unfold mass; split <;> norm_num)
    (hereditary B j) univ t (by linarith) hh
  refine ⟨S,(mem_powersetCard.mp hS).2,?_,hg⟩
  by_contra h
  simp [mass,h] at hs

#print axioms exact_distance


end RA18.Volume.Shell

module
public import RA18.Block
public import RA18.Spectral
@[expose] public section

/-! A fixed real scalar-input block cannot give unbounded normalized growth. -/
open Matrix Finset Module
noncomputable section
namespace RA18
variable {ι κ : Type} [Fintype ι] [Fintype κ] {q : ℕ}

def lifted (B : Frame κ q) (a : κ → ℝ) (p : ι → ℝ) (y : ι → Fin q → ℝ) (i : ι) :=
  B *ᵥ y i + p i • a

def twoSamples {ι : Type} [Fintype ι] (E F : Space ι) (v : ι → ℝ) (S T : Finset ι) (d K D : ℝ) :=
  v ∈ F ∧ v ≠ 0 ∧ 0 < K ∧ 0 < D ∧
  ∀ w ∈ E, score v w ≤ (∑ i ∈ T, (w i)^2) ∧
    energy w ≤ D * (∑ i ∈ T, (w i)^2) ∧
    ∀ b : ℝ, 0 < b → energy w ≤
      (d*b+K) * ((∑ i ∈ S, (w i)^2) + score v w / b)

lemma sum_samples (B : Frame κ q) (a : κ → ℝ) {v : κ → ℝ} {S T : Finset κ}
    {m K D : ℝ} (hm0 : 0 ≤ m) (hs : S.card ≤ q) (ht : T.card ≤ q+1)
    (h : twoSamples (B.mulVecLin.range ⊔ ℝ ∙ a) (Bᵀ.mulVecLin.ker) v S T m K D) :
    ∀ (ι : Type) [Fintype ι] (I : Finset ι),
      ∃ J : ι → Finset κ, (∑ i, (J i).card) ≤ Fintype.card ι * q + I.card ∧
      ∀ (b : ℝ), 0 < b → ∀ p : ι → ℝ, energy p ≤ b * (∑ i ∈ I, (p i)^2) →
      ∀ y : ι → Fin q → ℝ, ∑ i, energy (lifted B a p y i) ≤
        (m*b+(K+D)) * ∑ i, ∑ j ∈ J i, (lifted B a p y i j)^2 := by
  classical
  let E : Space κ := B.mulVecLin.range ⊔ ℝ ∙ a
  obtain ⟨hv,hvn,hK,hD,H⟩ := h
  have hB x : B *ᵥ x ∈ E := Submodule.mem_sup_left ⟨x,rfl⟩
  have haE : a ∈ E := Submodule.mem_sup_right (Submodule.mem_span_singleton_self a)
  intro ι inst I
  let J := fun i => if i ∈ I then T else S
  refine ⟨J,?_,?_⟩
  · calc
      _ ≤ ∑ i, (q + if i ∈ I then 1 else 0) := by
        refine sum_le_sum fun i _ => ?_
        unfold J; split <;> omega
      _ = _ := by rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul]; simp
  intro b hb p hp y
  let W := lifted B a p y
  have hm : 0 ≤ m*b+K := by positivity
  have he i : W i ∈ E := E.add_mem (hB _) (E.smul_mem _ haE)
  have hvp : 0 < energy v := energy_pos hvn
  let c := (a ⬝ᵥ v)^2 / energy v
  have hc : 0 ≤ c := div_nonneg (sq_nonneg _) hvp.le
  have eq (i) : score v (W i) = c * (p i)^2 := by
    have hi : (B *ᵥ y i) ⬝ᵥ v = 0 := by
      rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,show Bᵀ *ᵥ v = 0 from hv,
        zero_dotProduct]
    unfold W lifted score c
    rw [add_dotProduct,hi,zero_add,smul_dotProduct,smul_eq_mul,mul_pow]
    ring
  let e := fun i => ∑ j ∈ J i, (W i j)^2
  have en i : 0 ≤ e i := sum_nonneg fun _ _ => sq_nonneg _
  have hscore : ∑ i, score v (W i) / b ≤ ∑ i ∈ I, e i := by
    rw [← sum_div,div_le_iff₀ hb]
    simp_rw [eq]
    rw [← mul_sum]
    calc
      _ ≤ c * (b * ∑ i ∈ I, (p i)^2) := mul_le_mul_of_nonneg_left hp hc
      _ = (∑ i ∈ I, c * (p i)^2) * b := by rw [← mul_sum]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hb.le
        refine sum_le_sum fun i hi => ?_
        rw [← eq]
        simpa [e,J,hi] using (H _ (he i)).1
  have localEst (i) : energy (W i) ≤
      (m*b+K) * ((if i ∈ I then 0 else e i) + score v (W i)/b) + D*e i := by
    by_cases hi : i ∈ I
    · have h : energy (W i) ≤ D*e i := by simpa [e,J,hi] using (H _ (he i)).2.1
      apply h.trans
      simp only [hi,ite_true,zero_add]
      exact le_add_of_nonneg_left (mul_nonneg hm (div_nonneg
        (div_nonneg (sq_nonneg _) hvp.le) hb.le))
    · apply le_trans _ (le_add_of_nonneg_right (mul_nonneg hD.le (en i)))
      simpa [e,J,hi] using (H _ (he i)).2.2 b hb
  have htotal : (∑ i, if i ∈ I then (0:ℝ) else e i) + (∑ i, score v (W i)/b) ≤ ∑ i, e i := by
    apply le_trans (add_le_add le_rfl hscore)
    rw [← univ_inter I,← sum_ite_mem]
    rw [← sum_add_distrib]
    exact sum_le_sum (fun i _ => by by_cases h : i ∈ I <;> simp [h])
  have hfinal := sum_le_sum (s := univ) fun i _ => localEst i
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib] at hfinal
  change (∑ i, energy (W i)) ≤ (m*b+(K+D))*(∑ i, e i)
  rw [← add_assoc,add_mul]
  exact hfinal.trans (add_le_add (mul_le_mul_of_nonneg_left htotal hm) le_rfl)

lemma split_block (B : Frame κ q) (a : κ → ℝ) (ho : ortho B)
    (ha : a ≠ 0) (hab : Bᵀ *ᵥ a = 0) :
    finrank ℝ ↥(B.mulVecLin.range ⊔ ℝ ∙ a : Space κ) ≤ q+1 ∧
      Nonempty (Split (B.mulVecLin.range ⊔ ℝ ∙ a) Bᵀ.mulVecLin.ker) := by
  classical
  let E : Space κ := B.mulVecLin.range ⊔ ℝ ∙ a
  let F : Space κ := Bᵀ.mulVecLin.ker
  have hB x : B *ᵥ x ∈ E := Submodule.mem_sup_left ⟨x,rfl⟩
  have haE : a ∈ E := Submodule.mem_sup_right (Submodule.mem_span_singleton_self a)
  have hd : finrank ℝ E ≤ q+1 := by
    have h : a ∉ B.mulVecLin.range := by
      rintro ⟨x,hx⟩
      have H := hab
      rw [← hx,mulVecLin_apply,mulVec_mulVec,show Bᵀ*B=1 from ho,one_mulVec] at H
      exact ha (by rw [← hx,H,mulVecLin_apply,mulVec_zero])
    unfold E
    rw [Submodule.finrank_sup_span_singleton h]
    have h' := B.mulVecLin.finrank_range_le
    simp only [finrank_pi,Fintype.card_fin] at h'
    omega
  let L := B.mulVecLin.comp Bᵀ.mulVecLin
  have hF x : L x - x ∈ F := by
    change Bᵀ *ᵥ (B *ᵥ (Bᵀ *ᵥ x) - x) = 0
    rw [mulVec_sub,mulVec_mulVec,show Bᵀ * B = 1 from ho,one_mulVec,sub_self]
  have hO x : L x ⬝ᵥ (L x - x) = 0 := by
    change (B *ᵥ (Bᵀ *ᵥ x)) ⬝ᵥ (L x - x) = 0
    rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,
      show Bᵀ *ᵥ (L x - x) = 0 from hF x,zero_dotProduct]
  let s : Split E F := ⟨L, fun x => hB _,hF,hO,a,haE,hab,ha⟩
  exact ⟨hd,⟨s⟩⟩

/-- The constant precedes the parent dimensions and the parent choice.
For every signal p with the stated parent bound and every private input y,
the same child coordinates work. The child count is at most n q + |I|. -/
theorem real_block (B : Frame κ q) (a : κ → ℝ) (ho : ortho B)
    (ha : a ≠ 0) (hab : Bᵀ *ᵥ a = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (I : Finset ι),
      ∃ J : ι → Finset κ, (∑ i, (J i).card) ≤ Fintype.card ι * q + I.card ∧
      ∀ (b : ℝ), 0 < b → ∀ p : ι → ℝ, energy p ≤ b * (∑ i ∈ I, (p i)^2) →
      ∀ y : ι → Fin q → ℝ, ∑ i, energy (lifted B a p y i) ≤
        ((Fintype.card κ:ℝ)*b+C) * ∑ i, ∑ j ∈ J i, (lifted B a p y i j)^2 := by
  obtain ⟨hd,⟨s⟩⟩ := split_block B a ho ha hab
  obtain ⟨v,S,T,K,D,hv,hvn,_,hs,ht,hK,hD,H⟩ := block_pair s
  refine ⟨K+D,add_pos hK hD,?_⟩
  exact sum_samples B a (m := Fintype.card κ) (v := v) (S := S) (T := T) (by positivity)
    (by omega) (by omega) ⟨hv,hvn,hK,hD,H⟩

/-- Additive errors remain bounded after normalizing by the growing row count. -/
theorem bounded_growth (m C : ℝ) (hm : 2 ≤ m) (hc : 0 ≤ C) (b : ℕ → ℝ)
    (h : ∀ k, b (k+1) ≤ m*b k + C) (k : ℕ) :
    b k + C ≤ m^k * (b 0+C) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    have h' := mul_le_mul_of_nonneg_left ih (show 0 ≤ m by linarith)
    nlinarith [h k]

end RA18

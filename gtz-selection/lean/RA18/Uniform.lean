module
public import RA18.Robust
public import RA18.Recursion
@[expose] public section

/-! Effective sampling bounds independent of the geometry of the local block. -/
open Matrix Finset Module
noncomputable section
namespace RA18
variable {ι : Type} [Fintype ι] {E F : Space ι} {u v : ι → ℝ}
  {S Z : Finset ι} {t d K : ℝ}

def removeRay (u v w : ι → ℝ) := w - ((w ⬝ᵥ v)/(u ⬝ᵥ v)) • u

lemma principal_d (hv : v ≠ 0) (hn : u ⬝ᵥ v ≠ 0)
    (h : energy u * energy v ≤ d * (u ⬝ᵥ v)^2) (w : ι → ℝ) :
    energy (((w ⬝ᵥ v) / (u ⬝ᵥ v)) • u) ≤ d * score v w := by
  rw [energy_smul,div_pow,score]
  have hp := energy_pos hv
  field_simp
  rw [div_le_iff₀ (sq_pos_of_ne_zero hn)]
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (w ⬝ᵥ v))]

lemma remove_bound (hv : v ≠ 0) (hn : u ⬝ᵥ v ≠ 0) (hd : 0 < d)
    (h : energy u * energy v ≤ d * (u ⬝ᵥ v)^2) (w : ι → ℝ) :
    energy (removeRay u v w) ≤ 2*(1+d)*energy w := by
  have h1 : score v w ≤ energy w := score_le (subset_univ _) hv w
  have h2 := (principal_d hv hn h w).trans (mul_le_mul_of_nonneg_left h1 hd.le)
  exact (twice_sub w _).trans (by linarith)

lemma remove_eq {f w : ι → ℝ} {c : ℝ} (hn : u ⬝ᵥ v ≠ 0)
    (he : w-f = c • u) : removeRay u v w = removeRay u v f := by
  have e : w = f + c • u := by rw [← he]; abel
  have h : (w ⬝ᵥ v)/(u ⬝ᵥ v) = (f ⬝ᵥ v)/(u ⬝ᵥ v)+c := by
    rw [e,add_dotProduct,smul_dotProduct,smul_eq_mul,add_div,mul_div_cancel_right₀ _ hn]
  unfold removeRay
  rw [h,add_smul,e]
  abel

lemma off_bound (hu : Pivot E t u S) (hv : v ≠ 0) (hn : u ⬝ᵥ v ≠ 0)
    (hk : (10/t)^S.card ≤ K) (hd : 0 < d) (h : energy u * energy v ≤ d*(u ⬝ᵥ v)^2)
    (w) (hw : w ∈ E) :
    energy (removeRay u v w) ≤ (2*(1+d)*K)*(∑ i ∈ S, (w i)^2) := by
  obtain ⟨f,hf,hfz,hfe⟩ := hu.lift w
  obtain ⟨c,hc⟩ := hu.line _ (E.sub_mem hw hf) (fun i hi => by simp [hfz _ hi])
  rw [remove_eq hn hc,mul_assoc (2*(1+d))]
  apply (remove_bound hv hn hd h _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact hfe.trans (mul_le_mul_of_nonneg_right hk (sum_nonneg fun _ _ => sq_nonneg _))

lemma restriction_bound [DecidableEq ι] (w f : ι → ℝ) (Z : Finset ι)
    (he : ∀ i ∈ Z, f i = w i) (ho : w ⬝ᵥ f = 0)
    (hk : energy f ≤ K * (∑ i ∈ Z, (w i)^2)) (hK : 0 ≤ K) :
    energy w ≤ (1+K) * (∑ i ∈ Zᶜ, (w i)^2) := by
  have h1 : (∑ i ∈ Z, (w i)^2) = -∑ i ∈ Zᶜ, w i * f i := by
    rw [eq_neg_iff_add_eq_zero]
    have h : ∑ i ∈ Z, (w i)^2 = ∑ i ∈ Z, w i * f i := by
      exact sum_congr rfl fun i hi => by rw [he i hi,sq]
    rw [h,sum_add_sum_compl]
    exact ho
  have h2 : (∑ i ∈ Z, (w i)^2)^2 ≤
      (∑ i ∈ Zᶜ, (w i)^2) * (K * ∑ i ∈ Z, (w i)^2) := by
    conv_lhs => rw [h1,neg_sq]
    apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => sq_nonneg _)
    exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sq_nonneg _)) hk
  rw [energy,← sum_add_sum_compl Z]
  have h0 : 0 ≤ ∑ i ∈ Z, (w i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  rcases h0.eq_or_lt with h0|h0
  · linarith [mul_nonneg hK (show 0 ≤ ∑ i ∈ Zᶜ, (w i)^2 from sum_nonneg fun _ _ => sq_nonneg _)]
  apply le_of_mul_le_mul_right _ h0
  linarith only [h2]

def factors (E F : Space ι) :=
  ∀ u ∈ E, ∀ w ∈ E, ∀ v ∈ F, ∀ f ∈ F, (w ⬝ᵥ f)*(u ⬝ᵥ v) = (w ⬝ᵥ v)*(u ⬝ᵥ f)

lemma on_bound [DecidableEq ι] (hf : factors E F) (hu : u ∈ E) (hun : u ≠ 0)
    (hv : Pivot F t v Z) (hn : u ⬝ᵥ v ≠ 0) (hk : (10/t)^Z.card ≤ K) (hK : 0 ≤ K)
    (hd : 0 < d) (h : energy u * energy v ≤ d*(u ⬝ᵥ v)^2) (w) (hw : w ∈ E) :
    energy w ≤ (1+2*(1+d)*K)*(∑ i ∈ Zᶜ, (w i)^2) := by
  obtain ⟨g,hg,hgz,hge⟩ := hv.lift w
  apply restriction_bound w (removeRay v u g) Z _ _ _ (by positivity)
  · intro i hi
    simp [removeRay,hgz i hi,hv.vanish i hi]
  · rw [removeRay,dotProduct_sub,dotProduct_smul,smul_eq_mul,
      dotProduct_comm g u,dotProduct_comm v u,sub_eq_zero]
    field_simp
    linarith only [hf u hu w hw v hv.mem g hg]
  · rw [dotProduct_comm u v,mul_comm (energy u)] at h
    rw [dotProduct_comm] at hn
    rw [mul_assoc (2*(1+d))]
    apply (remove_bound hun hn hd h _).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact hge.trans (mul_le_mul_of_nonneg_right hk (sum_nonneg fun _ _ => sq_nonneg _))

theorem uniform_pair (s : Split E F) (hf : factors E F)
    {e : ℝ} (he : 0 < e) (he' : e ≤ 1) (ht : 0 < t)
    (hsm : 64*(Fintype.card ι:ℝ)^2*t ≤ e^2)
    (hd : d = (1+2*e)*(Fintype.card ι:ℝ)) (hK : K = 2*(1+d)*(10/t)^(Fintype.card ι)) :
    ∃ (v : ι → ℝ) (S T : Finset ι), S.card+1 = finrank ℝ E ∧ T.card + finrank ℝ F = Fintype.card ι + 1 ∧
      twoSamples E F v S T d K (1+K) := by
  classical
  obtain ⟨u,v,S,Z,hu,hv,h⟩ := robust_correlation s he he' ht hsm
  rw [← hd] at h
  have hp := (mul_pos (energy_pos hu.ne) (energy_pos hv.ne)).trans_le h
  have hn : u ⬝ᵥ v ≠ 0 := fun he => by simp [he] at hp
  have hdp := pos_of_mul_pos_left hp (sq_nonneg _)
  have ht' : t ≤ 1 := by
    obtain ⟨i,_⟩ := has_coord hu.ne
    have : Nonempty ι := ⟨i⟩
    have hc : 1 ≤ (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ (Fintype.card ι:ℝ)^2 by nlinarith) ht.le]
  have hkp : 0 < K := by rw [hK]; positivity
  have hk (U : Finset ι) : (10/t)^U.card ≤ (10/t)^(Fintype.card ι) :=
    pow_le_pow_right₀ ((le_div_iff₀ ht).mpr (by linarith)) (card_le_univ _)
  have hzc := card_le_univ Z
  have hT : supp v ⊆ Zᶜ :=
    fun i hi => mem_compl.mpr (fun hi' => memsupp.mp hi (hv.vanish i hi'))
  refine ⟨v,S,Zᶜ,hu.size,by rw [card_compl,← hv.size]; omega,
    hv.mem,hv.ne,hkp,by positivity,fun w hw => ⟨score_le hT hv.ne w,?_,fun b hb => ?_⟩⟩
  · rw [hK]
    exact on_bound hf hu.mem hu.ne hv hn (hk Z) (by positivity) hdp h _ hw
  have hm := mul_pos hdp hb
  apply le_trans (energy_split w (((w ⬝ᵥ v)/(u ⬝ᵥ v)) • u) hm hkp)
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (add_pos hm hkp).le
  · rw [div_le_iff₀ hkp,mul_comm,hK]
    exact off_bound hu hv.ne hn (hk S) hdp h _ hw
  · rw [div_le_iff₀ hm,mul_comm,mul_assoc,mul_div_cancel₀ _ hb.ne']
    exact principal_d hv.ne hn h w


variable {κ : Type} [Fintype κ] {q : ℕ}

lemma factors_block (B : Frame κ q) (a : κ → ℝ) :
    factors (B.mulVecLin.range ⊔ ℝ ∙ a) (Bᵀ.mulVecLin.ker) := by
  let E : Space κ := B.mulVecLin.range ⊔ ℝ ∙ a
  let F : Space κ := Bᵀ.mulVecLin.ker
  have h (u) (hu : u ∈ E) : ∃ c : ℝ, ∀ z ∈ F, u ⬝ᵥ z = c * (a ⬝ᵥ z) := by
    obtain ⟨_,⟨x,rfl⟩,_,hg,rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hg
    refine ⟨c,fun z hz => ?_⟩
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul,mulVecLin_apply,
      dotProduct_comm (B *ᵥ x),dotProduct_mulVec,← mulVec_transpose,show Bᵀ *ᵥ z = 0 from hz,
      zero_dotProduct,zero_add]
  intro u hu w hw v hv f hf
  obtain ⟨c,hc⟩ := h u hu
  obtain ⟨d,hd⟩ := h w hw
  rw [hc _ hv,hc _ hf,hd _ hv,hd _ hf]
  ring

def toll (M : ℕ) : ℝ := 1 + 4*(1+3*(M:ℝ))*(640*(M:ℝ)^2)^M

lemma local_toll {M m : ℕ} {e : ℝ} (hm : 1 ≤ m) (hm' : m ≤ M)
    (he : 0 < e) (he' : e ≤ 1) :
    let d := (1+2*e)*(m:ℝ)
    let t := e^2/(64*(m:ℝ)^2)
    let K := 2*(1+d)*(10/t)^m
    K + (1+K) ≤ toll M / e^(2*M) := by
  have hc : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hmM : (m:ℝ) ≤ M := by exact_mod_cast hm'
  have hd : (1+2*e)*(m:ℝ) ≤ 3*M := by nlinarith
  have hp : 0 < (m:ℝ) := by linarith
  have h1 : 10 / (e^2/(64*(m:ℝ)^2)) ≤ 640*(M:ℝ)^2/e^2 := by
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have h2 : 1 ≤ 640*(M:ℝ)^2/e^2 :=
    (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  have h3 := (pow_le_pow_left₀ (by positivity) h1 m).trans (pow_le_pow_right₀ h2 hm')
  conv_rhs at h3 => rw [div_pow,← pow_mul]
  have h4 := mul_le_mul (add_le_add_right hd 1) h3 (by positivity) (by positivity)
  have h5 : 1 ≤ 1/e^(2*M) :=
    (le_div_iff₀ (by positivity)).mpr (by simpa using pow_le_one₀ he.le he' (n := 2*M))
  dsimp only [toll]
  simp only [div_eq_mul_inv] at h4 h5 ⊢
  linarith only [h4,h5]

/-- The same explicit additive cost works on every real block of at most M rows. -/
theorem uniform_real_block (B : Frame κ q) (a : κ → ℝ) (ho : ortho B)
    (ha : a ≠ 0) (hab : Bᵀ *ᵥ a = 0) {M : ℕ} (hm : Fintype.card κ ≤ M)
    {e : ℝ} (he : 0 < e) (he' : e ≤ 1) (I : Finset ι) :
    ∃ J : ι → Finset κ, (∑ i, (J i).card) ≤ Fintype.card ι * q + I.card ∧
    ∀ (b : ℝ), 0 < b → ∀ p : ι → ℝ, energy p ≤ b * (∑ i ∈ I, (p i)^2) →
    ∀ y : ι → Fin q → ℝ, ∑ i, energy (lifted B a p y i) ≤
      ((1+2*e)*(Fintype.card κ:ℝ)*b+toll M/e^(2*M)) *
        ∑ i, ∑ j ∈ J i, (lifted B a p y i j)^2 := by
  obtain ⟨hd,⟨s⟩⟩ := split_block B a ho ha hab
  obtain ⟨i,_⟩ := has_coord ha
  have : Nonempty κ := ⟨i⟩
  have hcard : 0 < (Fintype.card κ:ℝ) := by exact_mod_cast Fintype.card_pos
  let m := (Fintype.card κ:ℝ)
  let d := (1+2*e)*m
  let t := e^2/(64*m^2)
  let K := 2*(1+d)*(10/t)^(Fintype.card κ)
  have htp : 0 < t := by unfold t m; positivity
  have ht : 64*m^2*t ≤ e^2 := by
    unfold t
    rw [mul_div_cancel₀ _ (by unfold m; positivity : 64*m^2 ≠ 0)]
  obtain ⟨v,S,T,hs,hT,h⟩ := uniform_pair s (factors_block B a) he he' htp ht
    (d := d) (K := K) rfl rfl
  have hr := Bᵀ.mulVecLin.finrank_range_add_finrank_ker
  have hr' := Bᵀ.mulVecLin.range.finrank_le
  simp only [finrank_pi,Fintype.card_fin] at hr hr'
  have hp : 0 ≤ d := by unfold d m; positivity
  obtain ⟨J,hJ,hb⟩ := sum_samples B a hp (by omega) (by omega) h ι I
  refine ⟨J,hJ,fun b hb' p hpp y => (hb b hb' p hpp y).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (local_toll Fintype.card_pos hm he he')) (sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _)

end RA18

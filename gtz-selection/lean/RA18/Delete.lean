module
public import RA18.Pencil
@[expose] public section

/-! Delete rows while retaining the spectral floor of the averaged polynomial. -/
open Complex Finset Matrix
noncomputable section
namespace RA18.Volume

variable {ι : Type} {r : ℕ}

def realGram (A : Frame ι r) (S : Finset ι) := ∑ i ∈ S, vecMulVec (A i) (A i)

lemma sample_real (A : Frame ι r) (S : Finset ι) (t : ℝ) :
    sample A S t = ((realGram A S - t • (1 : Matrix (Fin r) (Fin r) ℝ)).det : ℂ) := by
  change _ = ofRealHom _
  rw [RingHom.map_det,sample]
  congr 1
  ext i j : 1
  by_cases hi : i = j <;> simp [hi,realGram,gram,Matrix.sum_apply,rankOne,row,vecMulVec,RingHom.mapMatrix_apply]

lemma sample_entire (A : Frame ι r) (S : Finset ι) : Entire (sample A S) := by
  intro z _
  unfold sample
  simp only [Matrix.det_apply,Units.smul_def,zsmul_eq_mul,
    Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.mul analyticAt_const
  apply Finset.analyticAt_fun_prod
  intro i _
  exact analyticAt_const.sub (analyticAt_id.mul analyticAt_const)

lemma avg_entire (A : Frame ι r) (B : Finset (Finset ι)) (m : Finset ι → ℝ) :
    Entire (avg A B m) := by
  intro z _
  exact Finset.analyticAt_fun_sum _ fun S _ => analyticAt_const.mul (sample_entire A S _ trivial)

lemma avg_real (A : Frame ι r) (B : Finset (Finset ι)) (m : Finset ι → ℝ) (t : ℝ) :
    (avg A B m t).im = 0 := by
  simp [avg,Complex.im_sum,sample_real]

variable [DecidableEq ι]

lemma erase_base (s : Finset ι) (i : ι) (r : ℕ) :
    powersetCard r (s.erase i) = (powersetCard r s).filter (i ∉ ·) := by
  ext S
  simp only [mem_powersetCard,mem_filter]
  constructor
  · rintro ⟨h,hc⟩
    exact ⟨⟨h.trans (erase_subset _ _),hc⟩,fun hi => notMem_erase _ _ (h hi)⟩
  rintro ⟨⟨h,hc⟩,hi⟩
  exact ⟨fun j hj => mem_erase.mpr ⟨fun e => hi (e ▸ hj),h hj⟩,hc⟩

def tilt (m : Finset ι → ℝ) (u : ℝ) (i : ι) (S : Finset ι) :=
  (if i ∈ S then u else 1+u) * m S

theorem tilt_stable (B : Finset (Finset ι)) (m : Finset ι → ℝ)
    (hs : Stable B m) (u : ℝ) (hu : 0 < u) (i : ι) : Stable B (tilt m u i) := by
  intro y hy
  let z := Function.update y i ((u/(1+u):ℝ) * y i)
  have hz (j) : Upper (z j) := by
    by_cases h : j = i
    · subst j
      simp only [z,Function.update_self,Upper,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero]
      exact mul_pos (by positivity) (hy _)
    simpa [z,h] using hy j
  have he : ∑ S ∈ B, (tilt m u i S:ℂ) * ∏ j ∈ S, y j =
      ((1+u:ℝ):ℂ) * ∑ S ∈ B, (m S:ℂ) * ∏ j ∈ S, z j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    have hh : ∏ j ∈ S.erase i, z j = ∏ j ∈ S.erase i, y j := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [z,(mem_erase.mp hj).1]
    by_cases h : i ∈ S
    · rw [← Finset.prod_erase_mul _ _ h,← Finset.prod_erase_mul S z h,hh]
      simp only [tilt,h,ite_true,z,Function.update_self,ofReal_mul,ofReal_div]
      have hu' : ((1+u:ℝ):ℂ) ≠ 0 := by exact_mod_cast (show (1+u:ℝ) ≠ 0 by positivity)
      field_simp
    rw [erase_eq_of_notMem h] at hh
    rw [hh,tilt,ite_eq_right h,ofReal_mul]
    ring
  rw [he]
  exact mul_ne_zero (by exact_mod_cast (show (1+u:ℝ) ≠ 0 by positivity)) (hs z hz)

lemma tilt_avg (A : Frame ι r) (m : Finset ι → ℝ) (s : Finset ι) (i : ι) (u : ℝ) (z : ℂ) :
    avg A (powersetCard r s) (tilt m u i) z =
      avg A (powersetCard r (s.erase i)) m z + (u:ℂ) * avg A (powersetCard r s) m z := by
  rw [erase_base]
  unfold avg
  rw [sum_filter,Finset.mul_sum,← sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : i ∈ S <;> simp [tilt,h] <;> ring

lemma select_drop (A : Frame ι r) (m : Finset ι → ℝ) (s : Finset ι) (t : ℝ)
    (hr : r < s.card) (ht : 0 < (avg A (powersetCard r s) m t).re) :
    ∃ i ∈ s, 0 < (avg A (powersetCard r (s.erase i)) m t).re := by
  have he : ∑ i ∈ s, (avg A (powersetCard r (s.erase i)) m t).re =
      ((s.card-r:ℕ):ℝ) * (avg A (powersetCard r s) m t).re := by
    simp only [erase_base,avg,Complex.re_sum,sum_filter]
    rw [sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    obtain ⟨h,h'⟩ := mem_powersetCard.mp hS
    simp only [apply_ite Complex.re,zero_re,← Finset.sum_filter,filter_notMem_eq_sdiff,
      Finset.sum_const,nsmul_eq_mul,card_sdiff_of_subset h,h']
  by_contra! h
  have hn := Finset.sum_nonpos h
  rw [he] at hn
  exact hn.not_gt (mul_pos (by exact_mod_cast Nat.sub_pos_of_lt hr) ht)

end RA18.Volume

open Complex Finset Matrix
noncomputable section
namespace RA18.Volume

variable {ι : Type} {r : ℕ}

lemma gram_psd (A : Frame ι r) (S : Finset ι) : (realGram A S).PosSemidef :=
  posSemidef_sum _ fun i _ => by simpa using posSemidef_vecMulVec_self_star (A i)

lemma sample_left (A : Frame ι r) (S : Finset ι) : 0 < (sample A S (-1:ℝ)).re := by
  rw [sample_real,ofReal_re]
  have hp := (PosDef.one (n := Fin r) (R := ℝ)).add_posSemidef (gram_psd A S)
  simpa [add_comm] using hp.det_pos

lemma leaf (A : Frame ι r) (S : Finset ι) (t : ℝ)
    (hp : ∀ x ∈ Set.Icc (-1:ℝ) t, 0 < (sample A S x).re) :
    (realGram A S - t • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  have h := gram_psd A S
  have hh := h.isHermitian
  have he : ∀ i, t < hh.eigenvalues i := by
    intro i
    by_contra! hi
    have hx := hp _ ⟨(show (-1:ℝ) ≤ 0 by norm_num).trans (h.eigenvalues_nonneg i),hi⟩
    rw [sample_real,ofReal_re] at hx
    apply hx.ne'
    apply exists_mulVec_eq_zero_iff.mp
    refine ⟨⇑(hh.eigenvectorBasis i),?_,?_⟩
    · exact (WithLp.ofLp_eq_zero 2).ne.2 (hh.eigenvectorBasis.orthonormal.ne_zero i)
    rw [sub_mulVec,smul_mulVec,one_mulVec,hh.mulVec_eigenvectorBasis,sub_self]
  rw [hh.spectral_theorem]
  have hd : (Matrix.diagonal (fun i => hh.eigenvalues i - t)).PosDef :=
    PosDef.diagonal (fun i => sub_pos.mpr (he i))
  let f := Unitary.conjStarAlgAut ℝ (Matrix (Fin r) (Fin r) ℝ) hh.eigenvectorUnitary
  have hd' : Matrix.diagonal (RCLike.ofReal ∘ hh.eigenvalues : Fin r → ℝ) -
      t • (1 : Matrix (Fin r) (Fin r) ℝ) = Matrix.diagonal (fun i => hh.eigenvalues i - t) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have H : (f (Matrix.diagonal fun i => hh.eigenvalues i - t)).PosDef := by
    simpa [f,Unitary.isUnit_coe.posDef_star_right_conjugate_iff] using hd
  rw [← hd',map_sub,map_smul,map_one] at H
  exact H

variable [Fintype ι] [DecidableEq ι]

def Hereditary (r : ℕ) (m : Finset ι → ℝ) : Prop :=
  ∀ s : Finset ι, (∃ S ∈ powersetCard r s, 0 < m S) → Stable (powersetCard r s) m

omit [Fintype ι] [DecidableEq ι] in
lemma support (A : Frame ι r) (B : Finset (Finset ι)) (m : Finset ι → ℝ)
    (hm : ∀ S, 0 ≤ m S) (t : ℝ) (ht : 0 < (avg A B m t).re) :
    ∃ S ∈ B, 0 < m S := by
  by_contra! hf
  have he : avg A B m t = 0 :=
    Finset.sum_eq_zero fun S hS => by simp [(hm S).antisymm (hf S hS)]
  simp [he] at ht

omit [Fintype ι] [DecidableEq ι] in
lemma left (A : Frame ι r) (B : Finset (Finset ι)) (m : Finset ι → ℝ)
    (hm : ∀ S, 0 ≤ m S) (hs : ∃ S ∈ B, 0 < m S) :
    0 < (avg A B m (-1:ℝ)).re := by
  obtain ⟨S,hS,he⟩ := hs
  simp only [avg,Complex.re_sum,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  exact Finset.sum_pos' (fun T _ => mul_nonneg (hm T) (sample_left A T).le)
    ⟨S,hS,mul_pos he (sample_left A S)⟩

theorem delete (A : Frame ι r) (m : Finset ι → ℝ)
    (hm : ∀ S, 0 ≤ m S) (hs : Hereditary r m) (s : Finset ι) (t : ℝ) (ht : -1 < t)
    (hp : ∀ x ∈ Set.Icc (-1:ℝ) t, 0 < (avg A (powersetCard r s) m x).re) :
    ∃ S ∈ powersetCard r s, 0 < m S ∧
      (realGram A S - t • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  have he := hp t (Set.right_mem_Icc.mpr ht.le)
  have hy := support A _ m hm t he
  by_cases hr : r < s.card
  · obtain ⟨i,hi,hq⟩ := select_drop A m s t hr he
    have hg := left A _ m hm (support A _ m hm t hq)
    have hm' (u : ℝ) (hu : 0 < u) (z : ℂ) (hz : z.im ≠ 0) :
        avg A (powersetCard r (s.erase i)) m z + (u:ℂ) * avg A (powersetCard r s) m z ≠ 0 := by
      rw [← tilt_avg]
      exact rooted A _ _ (tilt_stable _ _ (hs s hy) u hu i)
        (fun _ h => (mem_powersetCard.mp h).2) z hz
    obtain ⟨S,hS,hh⟩ := delete A m hm hs (s.erase i) t ht
      (interval ht (avg_entire A _ m) (avg_entire A _ m) (avg_real A _ m)
        (avg_real A _ m) hm' hp hg hq)
    exact ⟨S,mem_powersetCard.mpr
      ⟨(mem_powersetCard.mp hS).1.trans (erase_subset _ _),(mem_powersetCard.mp hS).2⟩,hh⟩
  obtain ⟨S,hS,h⟩ := hy
  obtain ⟨hh,hc⟩ := mem_powersetCard.mp hS
  have hr' : r = s.card := le_antisymm (hc ▸ card_le_card hh) (le_of_not_gt hr)
  rw [hr',powersetCard_self,mem_singleton] at hS
  subst S
  refine ⟨s,mem_powersetCard.mpr ⟨subset_rfl,hr'.symm⟩,h,leaf A s t ?_⟩
  intro x hx
  specialize hp x hx
  rw [show powersetCard r s = {s} by rw [hr',powersetCard_self],avg,sum_singleton,mul_re,ofReal_im,ofReal_re,zero_mul,sub_zero] at hp
  exact pos_of_mul_pos_right hp h.le
termination_by s.card
decreasing_by exact card_erase_lt_of_mem hi

#print axioms delete
end RA18.Volume

module
public import RA18.Glue
@[expose] public section

/-! An elementary weighted plane theorem, following the reduction of Sun.
The elimination lemma works for arbitrary finite-dimensional real moment data. -/
open Finset
noncomputable section
namespace RA18
variable {ι X : Type} {d : ℕ}

lemma relation (s : Finset ι) (v : ι → Fin d → ℝ) (hs : d < s.card) :
    ∃ f : ι → ℝ, (∀ j, ∑ i ∈ s, f i * v i j = 0) ∧ ∃ i ∈ s, f i ≠ 0 := by
  have h : ¬LinearIndepOn ℝ v s := by
    intro hi
    have he := hi.linearIndependent.fintype_card_le_finrank
    simp at he
    omega
  obtain ⟨f,hf,hne⟩ := not_linearIndepOn_finset_iff.mp h
  exact ⟨f,fun j => by simpa [Finset.sum_apply] using congrFun hf j,hne⟩

lemma signed_relation (s : Finset ι) (v : ι → Fin d → ℝ) (hs : d < s.card) :
    ∃ f : ι → ℝ, (∀ j, ∑ i ∈ s, f i * v i j = 0) ∧ 0 ≤ ∑ i ∈ s, f i ∧
      ∃ i ∈ s, 0 < f i := by
  obtain ⟨f,hf,i,hi,hn⟩ := relation s v hs
  have aux (g : ι → ℝ) (h : 0 ≤ ∑ j ∈ s, g j) (hni : g i ≠ 0) :
      ∃ j ∈ s, 0 < g j := by
    by_contra! hall
    exact hni ((sum_eq_zero_iff_of_nonpos hall).mp
      (le_antisymm (sum_nonpos hall) h) i hi)
  rcases le_total 0 (∑ i ∈ s, f i) with h|h
  · exact ⟨f,hf,h,aux _ h hn⟩
  · have h' : 0 ≤ ∑ i ∈ s, -f i := by simpa using h
    exact ⟨fun i => -f i,fun j => by simp [neg_mul,hf], h',aux _ h' (neg_ne_zero.mpr hn)⟩

theorem compress (v : ι → Fin d → ℝ) (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∃ (t : Finset ι) (u : ι → ℝ), t ⊆ s ∧ t.card ≤ d ∧ (∀ i ∈ t, 0 ≤ u i) ∧
    (∑ i ∈ t, u i) ≤ (∑ i ∈ s, w i) ∧
    ∀ j, ∑ i ∈ t, u i * v i j = ∑ i ∈ s, w i * v i j := by
  classical
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    by_cases hs : s.card ≤ d
    · exact ⟨s,w,Subset.rfl,hs,hw,le_rfl,fun _ => rfl⟩
    obtain ⟨f,hf,hn,hp⟩ := signed_relation s v (by omega)
    obtain ⟨i,hi,hmin⟩ := exists_min_image (s.filter fun i => 0 < f i)
      (fun i => w i / f i) (by simpa [Finset.Nonempty] using hp)
    obtain ⟨hi,hfi⟩ := mem_filter.mp hi
    let z := w i / f i
    have hz : 0 ≤ z := div_nonneg (hw _ hi) hfi.le
    let u := fun j => w j - z * f j
    have hui : u i = 0 := sub_eq_zero.mpr (div_mul_cancel₀ (w i) hfi.ne').symm
    have hu (j) (hj : j ∈ s.erase i) : 0 ≤ u j := by
      have hj' := (mem_erase.mp hj).2
      apply sub_nonneg.mpr
      rcases le_or_gt (f j) 0 with h|h
      · exact (mul_nonpos_of_nonneg_of_nonpos hz h).trans (hw _ hj')
      exact (le_div_iff₀ h).mp (hmin j (mem_filter.mpr ⟨hj',h⟩))
    obtain ⟨t,a,ht,hd,ha,hm,he⟩ := ih _ (erase_ssubset hi) u hu
    refine ⟨t,a,ht.trans (erase_subset _ _),hd,ha,hm.trans ?_,fun j => (he j).trans ?_⟩
    · rw [sum_erase_eq_sub hi,hui,sub_zero]
      simp only [u,sum_sub_distrib,← mul_sum]
      exact sub_le_self _ (mul_nonneg hz hn)
    · rw [sum_erase_eq_sub hi,hui,zero_mul,sub_zero]
      simp only [u,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,hf,mul_zero,sub_zero]

lemma all_rows (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hs : ∑ i ∈ s, w i ≤ 1) (x : ι → ℝ) :
    ∑ i ∈ s, w i * (x i)^2 ≤ ∑ i ∈ s, (x i)^2 := by
  exact sum_le_sum fun i hi => mul_le_of_le_one_left (sq_nonneg _)
    ((single_le_sum hw hi).trans hs)

/-- Any nontrivial real relation allows at least one omission. -/
theorem omitRow (s : Finset ι) (w f : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hs : ∑ i ∈ s, w i ≤ 1) (hne : ∃ i ∈ s, f i ≠ 0) [DecidableEq ι] :
    ∃ i ∈ s, ∀ x : ι → ℝ, ∑ j ∈ s, f j * x j = 0 →
      ∑ j ∈ s, w j * (x j)^2 ≤ ∑ j ∈ s.erase i, (x j)^2 := by
  by_cases h : ∃ i ∈ s, w i = 0
  · obtain ⟨i,hi,he⟩ := h
    refine ⟨i,hi,fun x _ => ?_⟩
    have hh : ∑ j ∈ s.erase i, w j ≤ 1 := by simpa [sum_erase_eq_sub hi,he] using hs
    have hh' := all_rows _ w (fun j hj => hw j (mem_erase.mp hj).2) hh x
    simpa [sum_erase_eq_sub hi,he] using hh'
  push Not at h
  have hp (j) (hj : j ∈ s) := lt_of_le_of_ne (hw j hj) (h j hj).symm
  by_cases h1 : ∃ i ∈ s, 1 ≤ w i
  · obtain ⟨i,hi,he⟩ := h1
    have hall : ∀ j ∈ s, j = i := by
      intro j hj
      by_contra hji
      have he' : w j ≤ ∑ l ∈ s.erase i, w l :=
        single_le_sum (fun l hl => hw l (mem_erase.mp hl).2) (mem_erase.mpr ⟨hji,hj⟩)
      rw [sum_erase_eq_sub hi] at he'
      linarith [hp j hj]
    have heq : s = {i} := by ext j; simp; exact ⟨hall j,fun e => e.symm ▸ hi⟩
    subst s
    simp only [mem_singleton, exists_eq_left] at hne
    refine ⟨i,mem_singleton_self _,fun x hx => ?_⟩
    simp only [sum_singleton,mul_eq_zero] at hx
    simp [hx.resolve_left hne]
  push Not at h1
  let D := fun j => w j * (1-w j)
  have hD (j) (hj : j ∈ s) : 0 < D j := mul_pos (hp _ hj) (sub_pos.mpr (h1 j hj))
  obtain ⟨j,hj,hj'⟩ := hne
  obtain ⟨i,hi,hmax⟩ := exists_max_image s (fun i => (f i)^2 / D i) ⟨j,hj⟩
  let K := (f i)^2 / D i
  have hK : 0 < K := lt_of_lt_of_le (div_pos (sq_pos_of_ne_zero hj') (hD j hj)) (hmax j hj)
  have he : (f i)^2 = K * D i := (div_mul_cancel₀ _ (hD i hi).ne').symm
  refine ⟨i,hi,fun x hx => ?_⟩
  let g := fun j => (1-w j) * (x j)^2
  have hg (j) (hj : j ∈ s.erase i) : 0 ≤ g j :=
    mul_nonneg (sub_pos.mpr (h1 j (mem_erase.mp hj).2)).le (sq_nonneg _)
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul (s.erase i)
    (r := fun j => f j * x j) (f := w) (g := fun j => K * g j)
    (fun j hj => hw j (mem_erase.mp hj).2) (fun j hj => mul_nonneg hK.le (hg j hj))
    (fun j hj => by
      have hjs := (mem_erase.mp hj).2
      have he' : (f j)^2 ≤ K * D j := (div_le_iff₀ (hD _ hjs)).mp (hmax _ hjs)
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right he' (sq_nonneg (x j))).trans_eq
        (by unfold g D; ring))
  rw [sum_erase_eq_sub hi,hx,zero_sub,neg_sq,mul_pow,he,← mul_sum] at hcs
  have hh : (∑ j ∈ s.erase i, w j) ≤ 1-w i := by rw [sum_erase_eq_sub hi]; linarith
  have hz := hcs.trans (mul_le_mul_of_nonneg_right hh (mul_nonneg hK.le (sum_nonneg hg)))
  have ht : w i * (x i)^2 ≤ ∑ j ∈ s.erase i, g j := by
    apply le_of_mul_le_mul_left _ (mul_pos hK (sub_pos.mpr (h1 i hi)))
    unfold D at hz
    linarith
  simp only [g,sub_mul,one_mul,sum_sub_distrib] at ht
  rw [← sum_erase_add _ _ hi]
  linarith


variable [Fintype ι]

omit [Fintype ι] in
lemma moment (s : Finset ι) (u : ι → ℝ) (v : ι → Fin d → ℝ) (y : Fin d → ℝ) :
    (∑ i ∈ s, u i * (∑ j, v i j * y j)) =
    ∑ j, (∑ i ∈ s, u i * v i j) * y j := by
  simp only [mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

/-- If the rows use at most d linear coordinates and their squares at most
d+1 coordinates, the target constant holds for every choice of row scales. -/
theorem fewMoments (a : ι → X → ℝ)
    (v : ι → Fin d → ℝ) (y : X → Fin d → ℝ)
    (V : ι → Fin (d+1) → ℝ) (Y : X → Fin (d+1) → ℝ)
    (ha : ∀ i x, a i x = ∑ j, v i j * y x j)
    (hA : ∀ i x, (a i x)^2 = ∑ j, V i j * Y x j) :
    Good a d := by
  classical
  intro w c hw hs hc
  let B := fun i j => c i * V i j
  let b := fun i j => Real.sqrt (c i) * v i j
  let z := fun x i => Real.sqrt (c i) * a i x
  have hz (x i) : (z x i)^2 = cost a c x i := by
    simp only [z,mul_pow,Real.sq_sqrt (hc i),cost]
  obtain ⟨s,u,_,hcard,hu,hm,he⟩ := compress B univ w (fun i _ => hw i)
  have eq (x) : demand a w c x = ∑ i ∈ s, u i * (z x i)^2 := by
    have hh (i) : cost a c x i = ∑ j, B i j * Y x j := by
      simp only [cost,hA,B,mul_sum,mul_assoc]
    simp only [hz,demand,hh,moment,he]
  by_cases h : s.card ≤ d
  · refine ⟨s,h,fun x => ?_⟩
    rw [eq]
    simpa only [hz] using all_rows s u hu (hm.trans hs) (z x)
  obtain ⟨f,hf,hne⟩ := relation s b (by omega)
  obtain ⟨i,hi,hh⟩ := omitRow s u f hu (hm.trans hs) hne
  refine ⟨s.erase i,by have := card_erase_lt_of_mem hi; omega,fun x => ?_⟩
  have hrel : ∑ j ∈ s, f j * z x j = 0 := by
    have hb (j) : z x j = ∑ l, b j l * y x l := by
      simp only [z,ha,b,mul_sum,mul_assoc]
    simp only [hb,moment,hf,zero_mul,sum_const_zero]
  rw [eq]
  simpa only [hz] using hh _ hrel

theorem plane (a : ι → X → ℝ) (y z : X → ℝ) (u v : ι → ℝ)
    (h : ∀ i x, a i x = u i * y x + v i * z x) : Good a 2 := by
  apply fewMoments a (fun i => ![u i,v i]) (fun x => ![y x,z x])
    (fun i => ![(u i)^2,2*u i*v i,(v i)^2]) (fun x => ![(y x)^2,y x*z x,(z x)^2])
  · intro i x; simp [Fin.sum_univ_succ,h]
  · intro i x; simp [Fin.sum_univ_succ,h]; ring

/-- Replace one row by any number of mixtures with one additional signal. -/
theorem substitute {κ : Type} [Fintype κ] {a : ι → X → ℝ} {t : X → ℝ}
    {k : ℕ} (ha : Good (mark t a) (k+1)) (ht : ∃ x, t x ≠ 0)
    (z : X → ℝ) (u v : κ → ℝ) :
    Good (Sum.elim a (fun i x => u i * t x + v i * z x)) (k+1+1) := by
  refine glue (l := 1) ha ?_ ht
  apply plane _ t z (Option.elim' 1 u) (Option.elim' 0 v)
  rintro (_|i) x
  · simp [mark,Option.elim']
  · rfl

end RA18

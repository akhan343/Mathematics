module
public import Mathlib
@[expose] public section

/-! Continuous signed combinations of squares of support-minimal real vectors. -/
open Finset
noncomputable section
namespace RA18
variable {ι : Type} [Fintype ι]
abbrev Space (ι : Type) := Submodule ℝ (ι → ℝ)

def supp (x : ι → ℝ) := univ.filter (fun i => x i ≠ 0)
@[simp] lemma memsupp {x : ι → ℝ} {i : ι} : i ∈ supp x ↔ x i ≠ 0 := by simp [supp]

def Elementary (E : Space ι) (x : ι → ℝ) : Prop :=
  x ∈ E ∧ x ≠ 0 ∧ ¬∃ y ∈ E, y ≠ 0 ∧ supp y ⊂ supp x

def Fits (v x : ι → ℝ) := ∀ i, v i ≠ 0 → 0 < v i * x i

lemma has_coord {x : ι → ℝ} (h : x ≠ 0) : ∃ i, x i ≠ 0 := by
  by_contra! he
  exact h (funext he)

lemma smaller {E : Space ι} {x y : ι → ℝ} (hx : x ∈ E) (hy : y ∈ E)
    (hne : y ≠ 0) (hs : supp y ⊂ supp x) :
    ∃ z ∈ E, z ≠ 0 ∧ supp z ⊂ supp x ∧ Fits z x := by
  classical
  obtain ⟨i,hi⟩ := has_coord hne
  have hxi := memsupp.mp (hs.1 (memsupp.mpr hi))
  have hv : ∃ v ∈ E, supp v ⊂ supp x ∧ ∃ j, 0 < v j * x j := by
    rcases lt_or_gt_of_ne (mul_ne_zero hi hxi) with h|h
    · exact ⟨-y,E.neg_mem hy,by simpa [supp],i,by simp; exact h⟩
    · exact ⟨y,hy,hs,i,h⟩
  obtain ⟨v,hv,hsub,hp⟩ := hv
  obtain ⟨j,hj,hmin⟩ := exists_min_image (univ.filter fun j => 0 < v j * x j)
    (fun j => (x j)^2 / (v j * x j)) (by simpa [Finset.Nonempty] using hp)
  have hj' := (mem_filter.mp hj).2
  have hxj : x j ≠ 0 := right_ne_zero_of_mul hj'.ne'
  let t := (x j)^2 / (v j * x j)
  have ht : 0 ≤ t := div_nonneg (sq_nonneg _) hj'.le
  let z := x - t • v
  have hzero (k) (hk : x k = 0) : z k = 0 := by
    have h : v k = 0 := by
      by_contra h
      exact (memsupp.mp (hsub.1 (memsupp.mpr h))) hk
    simp [z,hk,h]
  have hle (k) : 0 ≤ z k * x k := by
    have hb : t * (v k * x k) ≤ (x k)^2 := by
      rcases le_or_gt (v k * x k) 0 with hh|hh
      · exact (mul_nonpos_of_nonneg_of_nonpos ht hh).trans (sq_nonneg _)
      exact (le_div_iff₀ hh).mp (hmin k (mem_filter.mpr ⟨mem_univ _,hh⟩))
    simp only [z,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    linarith
  refine ⟨z,E.sub_mem hx (E.smul_mem t hv),?_,?_,fun k hk =>
    lt_of_le_of_ne (hle k) (mul_ne_zero hk (mt (hzero k) hk)).symm⟩
  · obtain ⟨k,hk,hkn⟩ := (ssubset_iff_of_subset hsub.1).mp hsub
    simp only [memsupp,not_not] at hk hkn
    intro he
    exact hk (by simpa [z,hkn] using congrFun he k)
  · have hzx : supp z ⊆ supp x := fun k hk =>
      memsupp.mpr (mt (hzero k) (memsupp.mp hk))
    refine (ssubset_iff_of_subset hzx).mpr ⟨j,memsupp.mpr hxj,?_⟩
    have eq : t * (v j * x j) = (x j)^2 := div_mul_cancel₀ _ hj'.ne'
    have hh : z j * x j = 0 := by
      simp only [z,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; linarith
    simpa using (mul_eq_zero.mp hh).resolve_right hxj

lemma elementary_exists (E : Space ι) (x : ι → ℝ) (hx : x ∈ E) (hne : x ≠ 0) :
    ∃ u, Elementary E u ∧ Fits u x := by
  classical
  induction h : (supp x).card using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases he : Elementary E x
    · exact ⟨x,he,fun i hi => mul_self_pos.mpr hi⟩
    obtain ⟨y,hy,hyn,hsub⟩ : ∃ y ∈ E, y ≠ 0 ∧ supp y ⊂ supp x :=
      Classical.byContradiction fun hc => he ⟨hx,hne,hc⟩
    obtain ⟨z,hz,hzn,hzx,hfit⟩ := smaller hx hy hyn hsub
    obtain ⟨u,hu,huz⟩ := ih _ ((card_lt_card hzx).trans_eq h) z hz hzn rfl
    refine ⟨u,hu,fun i hi => ?_⟩
    have h1 := huz i hi
    have h2 := hfit i (right_ne_zero_of_mul h1.ne')
    rcases mul_pos_iff.mp h1 with h1|h1 <;> rcases mul_pos_iff.mp h2 with h2|h2
    · exact mul_pos h1.1 h2.2
    · linarith
    · linarith
    · exact mul_pos_of_neg_of_neg h1.1 h2.2

def signTag (x : ι → ℝ) := fun i => (decide (0 < x i),decide (x i < 0))

structure Pool (E : Space ι) where
  vecs : Finset (ι → ℝ)
  ne : ∀ u ∈ vecs, u ≠ 0
  cover : ∀ x ∈ E, x ≠ 0 → ∃ u ∈ vecs, Fits u x

theorem pool_of_cover (E : Space ι) {J : (ι → ℝ) → Prop}
    (hnz : ∀ u, J u → u ≠ 0)
    (h : ∀ x ∈ E, x ≠ 0 → ∃ u, J u ∧ Fits u x) :
    ∃ P : Pool E, ∀ u ∈ P.vecs, J u := by
  classical
  let D := {d : ι → Bool × Bool // ∃ x ∈ E, x ≠ 0 ∧ signTag x = d}
  have aux (d : D) : ∃ u, J u ∧ ∀ x, signTag x = d.val → Fits u x := by
    obtain ⟨y,hy,hn,he⟩ := d.property
    obtain ⟨u,hu,hf⟩ := h y hy hn
    refine ⟨u,hu,fun x hx i hi => ?_⟩
    have he' := congrFun (hx.trans he.symm) i
    simp only [signTag,Prod.mk.injEq,decide_eq_decide] at he'
    rcases mul_pos_iff.mp (hf i hi) with h|h
    · exact mul_pos h.1 (he'.1.mpr h.2)
    · exact mul_pos_of_neg_of_neg h.1 (he'.2.mpr h.2)
  choose u hu hc using aux
  have hh : ∀ a ∈ univ.image u, J a := by
    intro a ha
    obtain ⟨d,_,rfl⟩ := mem_image.mp ha
    exact hu d
  refine ⟨⟨univ.image u,fun a ha => hnz _ (hh a ha),fun x hx hn => ?_⟩,hh⟩
  · let d : D := ⟨signTag x,x,hx,hn,rfl⟩
    exact ⟨u d, mem_image_of_mem _ (mem_univ _),hc d _ rfl⟩

theorem pool_exists (E : Space ι) : ∃ P : Pool E, ∀ u ∈ P.vecs, Elementary E u :=
  pool_of_cover E (fun _ h => h.2.1) (elementary_exists E)

def wt (u x : ι → ℝ) : ℝ :=
  if h : (supp u).Nonempty then max 0 ((supp u).inf' h fun i => u i * x i) else 0

lemma wt_nn (u x : ι → ℝ) : 0 ≤ wt u x := by unfold wt; split; exact le_max_left ..; exact le_rfl

lemma wt_pos {u x : ι → ℝ} (hu : u ≠ 0) : 0 < wt u x ↔ Fits u x := by
  have hn : (supp u).Nonempty := by simpa [Finset.Nonempty] using has_coord hu
  simp [wt,hn,lt_inf'_iff,Fits]

lemma cont_wt (u : ι → ℝ) : Continuous (wt u) := by
  unfold wt
  by_cases hn : (supp u).Nonempty
  · simp only [hn, ↓reduceDIte]
    apply continuous_const.max
    have h := Continuous.finset_inf' (f := fun i (x : ι → ℝ) => u i * x i) hn
      (fun _ _ => by fun_prop)
    convert h using 1
    ext x
    rw [Finset.inf'_apply]
  · simp [hn,continuous_const]

namespace Pool
variable {E : Space ι} (P : Pool E)
def mass (x : ι → ℝ) (i : ι) := ∑ u ∈ P.vecs, wt u x * (u i)^2
def phi (x : ι → ℝ) (i : ι) :=
  ∑ u ∈ P.vecs, wt u x * (if 0 < u i then (u i)^2 else -(u i)^2)

theorem cont : Continuous P.phi := by
  apply continuous_pi
  intro i
  exact continuous_finsetSum _ fun u _ => (cont_wt u).mul continuous_const

lemma mnn (x : ι → ℝ) (i) : 0 ≤ P.mass x i :=
  sum_nonneg fun u _ => mul_nonneg (wt_nn u x) (sq_nonneg _)

lemma mass_pos {u x : ι → ℝ} (hu : u ∈ P.vecs) (hw : 0 < wt u x)
    {i} (hi : u i ≠ 0) : 0 < P.mass x i :=
  sum_pos' (fun v _ => mul_nonneg (wt_nn v x) (sq_nonneg _))
    ⟨u,hu,mul_pos hw (sq_pos_of_ne_zero hi)⟩

lemma pos_sign (x : ι → ℝ) {i} (hi : 0 < x i) : P.phi x i = P.mass x i := by
  refine sum_congr rfl fun u hu => ?_
  rcases (wt_nn u x).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  by_cases hz : u i = 0
  · simp [hz]
  have hf := (wt_pos (P.ne _ hu)).mp h i hz
  simp [pos_of_mul_pos_left hf hi.le]

lemma neg_sign (x : ι → ℝ) {i} (hi : x i ≤ 0) : P.phi x i = -P.mass x i := by
  unfold mass phi
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun u hu => ?_
  rcases (wt_nn u x).eq_or_lt with h|h
  · simp [← h]
  have hf : ¬ 0 < u i := fun hp => (mul_nonpos_of_nonneg_of_nonpos hp.le hi).not_gt
    ((wt_pos (P.ne _ hu)).mp h i hp.ne')
  simp [hf]

lemma phi_zero (x : ι → ℝ) {i} (hi : x i = 0) : P.phi x i = 0 := by
  refine sum_eq_zero fun u hu => ?_
  rcases (wt_nn u x).eq_or_lt with h|h
  · rw [← h,zero_mul]
  by_cases hz : u i = 0
  · simp [hz]
  simpa [hi] using (wt_pos (P.ne _ hu)).mp h i hz

lemma abs_phi (x : ι → ℝ) (i) : |P.phi x i| = P.mass x i := by
  rcases lt_or_ge 0 (x i) with h|h
  · rw [P.pos_sign x h,abs_of_nonneg (P.mnn x i)]
  · rw [P.neg_sign x h,abs_neg,abs_of_nonneg (P.mnn x i)]

lemma nonzero {x : ι → ℝ} (hx : x ∈ E) (hn : x ≠ 0) : P.phi x ≠ 0 := by
  obtain ⟨u,hu,hf⟩ := P.cover x hx hn
  have hnu := (P.ne _ hu)
  obtain ⟨i,hi⟩ := has_coord hnu
  have hm := P.mass_pos hu ((wt_pos hnu).mpr hf) hi
  intro h
  rw [← P.abs_phi,h] at hm
  simp at hm

end Pool
end RA18

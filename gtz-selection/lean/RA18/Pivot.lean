module
public import RA18.Block
@[expose] public section

/-! Quantitative conformal rays in arbitrary finite real subspaces. -/
open Finset Module
noncomputable section
namespace RA18
variable {ι : Type} [Fintype ι] {E : Space ι} {u x : ι → ℝ} {t : ℝ}

lemma en_nn (x : ι → ℝ) : 0 ≤ energy x := sum_nonneg fun _ _ => sq_nonneg _
lemma coord_bound (x : ι → ℝ) (i : ι) : (x i)^2 ≤ energy x :=
  single_le_sum (f := fun j => (x j)^2) (fun _ _ => sq_nonneg _) (mem_univ _)
lemma twice_add (x y : ι → ℝ) : energy (x+y) ≤ 2 * (energy x + energy y) := by
  simp only [energy,← sum_add_distrib,mul_sum,Pi.add_apply]
  exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - y i)]
lemma twice_sub (x y : ι → ℝ) : energy (x-y) ≤ 2 * (energy x + energy y) := by
  simpa [sub_eq_add_neg,energy] using twice_add x (-y)

def live (E : Space ι) (t : ℝ) (i : ι) := ∃ x ∈ E, t * energy x < (x i)^2

def mask (E : Space ι) (t : ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := by
  classical
  exact
    { toFun := fun y i => if live E t i then y i else 0
      map_add' := by intros; ext i; split <;> simp_all
      map_smul' := by intros; ext i; split <;> simp_all }

lemma mask_apply (E : Space ι) (t : ℝ) (x : ι → ℝ) (i : ι) [Decidable (live E t i)] :
    mask E t x i = if live E t i then x i else 0 := by
  classical
  simp [mask]

lemma bright (ht : (Fintype.card ι:ℝ)*t < 1) (hn : x ≠ 0) :
    ∃ i, t * energy x < (x i)^2 := by
  by_contra! h
  have hs := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc] at hs
  exact (mul_lt_of_lt_one_left (energy_pos hn) ht).not_ge hs

lemma mask_ne (ht : (Fintype.card ι:ℝ)*t < 1) (hx : x ∈ E) (hn : x ≠ 0) (hp : 0 ≤ t) :
    mask E t x ≠ 0 := by
  classical
  obtain ⟨i,hi⟩ := bright ht hn
  have hh : live E t i := ⟨x,hx,hi⟩
  intro h
  have hz : x i = 0 := by simpa [mask_apply,hh] using congrFun h i
  rw [hz] at hi
  exact (mul_nonneg hp (en_nn x)).not_gt (by simpa using hi)

def liftable (E : Space ι) (S : Finset ι) (K : ℝ) :=
  ∀ z : ι → ℝ, ∃ y ∈ E, (∀ i ∈ S, y i = z i) ∧ energy y ≤ K * ∑ i ∈ S, (z i)^2

def pivotSlice (E : Space ι) (i : ι) : Space ι := E ⊓ LinearMap.ker (LinearMap.proj i)

lemma pivot_dim {i : ι} (hx : x ∈ E) (hi : x i ≠ 0) :
    finrank ℝ E = finrank ℝ (pivotSlice E i) + 1 := by
  have hn : x ∉ pivotSlice E i := fun h => hi h.2
  have he : E = pivotSlice E i ⊔ ℝ ∙ x := by
    apply le_antisymm _ (sup_le inf_le_left (Submodule.span_le.mpr (by simpa)))
    intro y hy
    have hz : y - (y i / x i) • x ∈ pivotSlice E i := by
      refine ⟨E.sub_mem hy (E.smul_mem _ hx),?_⟩
      change y i - (y i / x i) * x i = 0
      rw [div_mul_cancel₀ _ hi,sub_self]
    exact Submodule.mem_sup.mpr ⟨_,hz,_,Submodule.mem_span_singleton.mpr ⟨_,rfl⟩,
      sub_add_cancel _ _⟩
  exact (congrArg (fun W : Space ι => finrank ℝ W) he).trans
    (Submodule.finrank_sup_span_singleton hn)

lemma lift_pivot [DecidableEq ι] {S : Finset ι} {K : ℝ} {i : ι} (h : liftable (pivotSlice E i) S K)
    (hk : 1 ≤ K) (ht : 0 < t) (ht' : t ≤ 1) (hi : live E t i) :
    i ∉ S ∧ liftable E (insert i S) ((10/t)*K) := by
  classical
  have hni : i ∉ S := by
    intro hs
    obtain ⟨y,hy,he,_⟩ := h (fun _ => 1)
    have hh : y i = 0 := hy.2
    exact zero_ne_one (hh.symm.trans (he i hs))
  refine ⟨hni,fun z => ?_⟩
  obtain ⟨v,hv,hv'⟩ := hi
  have hp := lt_of_le_of_lt (mul_nonneg ht.le (en_nn v)) hv'
  have hn : v i ≠ 0 := fun h => by simp [h] at hp
  let y := (z i / v i) • v
  have hy : y ∈ E := E.smul_mem _ hv
  have hb : energy y ≤ (z i)^2 / t := by
    unfold y
    rw [energy_smul,div_pow,div_mul_eq_mul_div,div_le_div_iff₀ hp ht]
    nlinarith only [mul_le_mul_of_nonneg_left hv'.le (sq_nonneg (z i))]
  obtain ⟨g,hg,he,hg'⟩ := h (z-y)
  refine ⟨y+g,E.add_mem hy hg.1,fun j hj => ?_,(twice_add _ _).trans ?_⟩
  · rcases mem_insert.mp hj with rfl|hj
    · have hh : g j = 0 := hg.2
      simp [y,hh,div_mul_cancel₀ _ hn]
    · simp [he _ hj]
  have h1 : ∑ j ∈ S, ((z-y) j)^2 ≤ 2*((∑ j ∈ S, (z j)^2) + energy y) := by
    have hy' : (∑ j ∈ S, (y j)^2) ≤ energy y :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add le_rfl hy') (by norm_num : (0:ℝ) ≤ 2))
    rw [← sum_add_distrib,mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [Pi.sub_apply]
    nlinarith [sq_nonneg (z j + y j)]
  rw [sum_insert hni]
  have hK : 0 ≤ K := by linarith
  have fg := hg'.trans (mul_le_mul_of_nonneg_left h1 hK)
  have hS : 0 ≤ ∑ j ∈ S, (z j)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have f1 := mul_le_mul_of_nonneg_right hk (en_nn y)
  have f2 := mul_le_mul_of_nonneg_left hb hK
  have f3 := mul_le_mul_of_nonneg_left (show (∑ j ∈ S, (z j)^2) ≤ (∑ j ∈ S, (z j)^2)/t
    from (le_div_iff₀ ht).mpr (mul_le_of_le_one_right hS ht')) hK
  have f4 := mul_nonneg hK (div_nonneg (sq_nonneg (z i)) ht.le)
  have f5 := mul_nonneg hK (div_nonneg hS ht.le)
  simp only [div_eq_mul_inv] at f2 f3 f4 f5 ⊢
  linarith only [fg,f1,f2,f3,f4,f5]


def clip (t : ℝ) (u : ι → ℝ) := fun i => if t*energy u < (u i)^2 then u i else 0

structure Pivot (E : Space ι) (t : ℝ) (u : ι → ℝ) (S : Finset ι) : Prop where
  mem : u ∈ E
  ne : u ≠ 0
  size : S.card + 1 = finrank ℝ E
  vanish : ∀ i ∈ S, u i = 0
  line : ∀ y ∈ E, (∀ i ∈ S, y i = 0) → ∃ c : ℝ, y = c • u
  lift : liftable E S ((10/t)^S.card)

/-- Project to coordinates carrying enough energy, then cut by a retained zero.
Small coordinates stay small as the subspace shrinks. -/
theorem stable_ray (ht : 0 < t) (ht' : t ≤ 1) (hm : (Fintype.card ι:ℝ)*t < 1)
    (hx : x ∈ E) (hn : x ≠ 0) :
    ∃ u S, Pivot E t u S ∧ Fits (clip t u) x := by
  classical
  induction he : finrank ℝ E using Nat.strong_induction_on generalizing E x with
  | ind n ih =>
    let D := mask E t
    obtain ⟨v,hv,hfit⟩ := elementary_exists (E.map D) (D x)
      (Submodule.mem_map.mpr ⟨x,hx,rfl⟩) (mask_ne hm hx hn ht.le)
    obtain ⟨w,hw,heq⟩ := Submodule.mem_map.mp hv.1
    subst v
    have wn : w ≠ 0 := fun he => hv.2.1 (by simp [he])
    by_cases hall : ∀ i, live E t i → w i ≠ 0
    · have hline (y) (hy : y ∈ E) : ∃ c : ℝ, y = c • w := by
        obtain ⟨i,hi⟩ := has_coord hv.2.1
        have hs : supp (D y) ⊆ supp (D w) := by
          intro j hj
          by_cases hl : live E t j
          · simpa [D,mask_apply,hl] using hall _ hl
          simp [D,mask_apply,hl] at hj
        have eq := cut hv (D y) (Submodule.mem_map.mpr ⟨y,hy,rfl⟩) hs i hi
        refine ⟨D y i / D w i,sub_eq_zero.mp ?_⟩
        by_contra h
        exact mask_ne hm (E.sub_mem hy (E.smul_mem _ hw)) h ht.le
          (by change D (_ - _ • _) = 0; rw [map_sub,map_smul]; exact sub_eq_zero.mpr eq)
      have hspace : E = ℝ ∙ w := by
        apply le_antisymm _ (Submodule.span_le.mpr (by simpa))
        intro y hy
        obtain ⟨c,hc⟩ := hline y hy
        exact Submodule.mem_span_singleton.mpr ⟨c,hc.symm⟩
      refine ⟨w,∅,⟨hw,wn,by rw [hspace,finrank_span_singleton wn]; simp,
        by simp,fun y hy _ => hline y hy,?_⟩,?_⟩
      · exact fun _ => ⟨0,E.zero_mem,by simp,by simp [energy]⟩
      intro i hi
      have hl : t * energy w < (w i)^2 := by
        by_contra h
        simp [clip,h] at hi
      have h : live E t i := ⟨w,hw,hl⟩
      simpa [D,mask_apply,h,clip,hl] using hfit i (by simpa [D,mask_apply,h] using hall i h)
    push Not at hall
    obtain ⟨i,hi,hw0⟩ := hall
    obtain ⟨a,ha,ha'⟩ := hi
    have hni : a i ≠ 0 := fun h => (mul_nonneg ht.le (en_nn a)).not_gt (by simpa [h] using ha')
    have hd := pivot_dim ha hni
    obtain ⟨u,S,hp,hc⟩ := ih (finrank ℝ (pivotSlice E i)) (by omega) (E := pivotSlice E i)
      (x := w) ⟨hw,hw0⟩ wn rfl
    have hk : 1 ≤ (10/t)^S.card :=
      one_le_pow₀ ((le_div_iff₀ ht).mpr (by linarith))
    obtain ⟨hnS,hL⟩ := lift_pivot hp.lift hk ht ht' ⟨a,ha,ha'⟩
    refine ⟨u,insert i S,⟨hp.mem.1,hp.ne,?_,?_,?_,?_⟩,?_⟩
    · rw [card_insert_of_notMem hnS,hp.size,hd]
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · exact hp.mem.2
      exact hp.vanish _ h
    · intro y hy hz
      exact hp.line y ⟨hy,hz _ (mem_insert_self _ _)⟩ (fun j hj => hz j (mem_insert_of_mem hj))
    · rw [card_insert_of_notMem hnS,pow_succ']
      exact hL
    intro j hj
    have hl : live E t j := by
      refine ⟨u,hp.mem.1,?_⟩
      by_contra h
      simp [clip,h] at hj
    have h1 := hc j hj
    have hwj := right_ne_zero_of_mul h1.ne'
    have h2 : 0 < w j * x j := by
      simpa [D,mask_apply,hl] using hfit j (by simpa [D,mask_apply,hl])
    rcases mul_pos_iff.mp h1 with h1|h1 <;> rcases mul_pos_iff.mp h2 with h2|h2
    · exact mul_pos h1.1 h2.2
    · linarith
    · linarith
    · exact mul_pos_of_neg_of_neg h1.1 h2.2

end RA18

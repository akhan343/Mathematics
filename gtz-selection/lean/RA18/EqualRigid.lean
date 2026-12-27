module
public import RA18.EqualFive
@[expose] public section
/-! Rank three. A larger covariance on at most five rows forces a complete
family of contacts. Without one, every six-point representation is rigid. -/
open Matrix Finset
noncomputable section
namespace RA18.Equality
open Contact Complete Cuts
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ℕ}
variable {A : Frame ι r} {C : Frame ι k} {S : Finset ι} {w : ι → ℝ}

def CompleteSet (A : Frame ι r) (w : ι → ℝ) :=
  ∃ T : Finset ι, T.card=r+1 ∧ GoodDeletions A w T

variable {B : Frame ι 3} {u : ι → ℝ}

theorem dominated (hf : Feasible B w) (hp : Spanning B w) (hs : S.card ≤ 5)
    (hu : ∀ i ∈ S, 0 ≤ u i) (hm : ∑ i ∈ S, u i ≤ 1)
    (h : ∀ x, Contact.cost B w x ≤ ∑ i ∈ S, u i * ((B *ᵥ x) i)^2) :
    CompleteSet B w := by
  let v i := if i ∈ S then u i else 0
  have he (x) : Contact.cost B v x = ∑ i ∈ S, u i * ((B *ᵥ x) i)^2 := by
    simp [v,Contact.cost,ite_mul]
  have hv (i : ι) : 0 ≤ v i := by unfold v;split;exact hu _ ‹_›;exact le_rfl
  have hl (x) := (h x).trans_eq (he x).symm
  have hf' : Feasible B v := by
    refine ⟨hv,?_,fun T => ?_⟩
    · simpa [mass,v,← sum_filter] using hm
    obtain ⟨x,hx,ht⟩ := hf.2.2 T
    exact ⟨x,hx,ht.trans (hl x)⟩
  let t := S.filter (fun i => 0 < u i)
  have ht : t ⊆ S := filter_subset _ _
  have hr : Represents B v t u := by
    refine ⟨fun i hi => (mem_filter.mp hi).2,
      (sum_le_sum_of_subset_of_nonneg ht (fun i hi _ => hu i hi)).trans hm,fun x => ?_⟩
    rw [he]
    refine sum_subset ht fun i hi hn => ?_
    have hz := (hu i hi).eq_or_lt.resolve_right (fun h => hn (mem_filter.mpr ⟨hi,h⟩))
    simp [← hz]
  obtain ⟨T,hn,ht'⟩ := short_three B hf' (fun x hx => (hp x hx).trans_le (hl x)) hr
    ((card_le_card ht).trans hs)
  exact ⟨T,hn,fun i hi x => (hl x).trans (ht' i hi x)⟩

theorem six_rigid (hn : Fintype.card ι = 6) (hf : Feasible B w)
    (hp : Spanning B w) (hc : ¬ CompleteSet B w) : rigid B := by
  intro f hm he
  by_contra hne
  have hpos : ∃ i, 0 < f i := by
    by_contra! h
    have h' : ∀ i ∈ univ, f i ≤ 0 := fun i _ => h i
    exact hne (funext fun i => (sum_eq_zero_iff_of_nonpos h').mp
      (le_antisymm (sum_nonpos h') hm) i (mem_univ i))
  obtain ⟨i,hi,hmin⟩ := exists_min_image (univ.filter fun j => 0 < f j)
    (fun j => w j / f j) (by simpa [Finset.Nonempty] using hpos)
  have hfi := (mem_filter.mp hi).2
  let z := w i / f i
  have hz : 0 ≤ z := div_nonneg (hf.1 _) hfi.le
  let v := fun j => w j - z * f j
  have hui : v i = 0 := sub_eq_zero.mpr (div_mul_cancel₀ (w i) hfi.ne').symm
  have hu (j) (_ : j ∈ univ.erase i) : 0 ≤ v j := by
    apply sub_nonneg.mpr
    rcases le_or_gt (f j) 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos hz h).trans (hf.1 _)
    exact (le_div_iff₀ h).mp (hmin j (mem_filter.mpr ⟨mem_univ _,h⟩))
  apply hc
  refine dominated hf hp (by rw [card_erase_of_mem (mem_univ i),card_univ,hn]) hu ?_ ?_
  · rw [sum_erase_eq_sub (mem_univ i),hui,sub_zero]
    simp only [v,sum_sub_distrib,← mul_sum]
    exact (sub_le_self _ (mul_nonneg hz hm)).trans hf.2.1
  intro x
  rw [sum_erase_eq_sub (mem_univ i),hui,zero_mul,sub_zero]
  simp only [Contact.cost,v,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
  linarith only [mul_nonpos_of_nonneg_of_nonpos hz (he x)]

omit [DecidableEq ι] in
lemma rigid_design (hn : Fintype.card ι = 6) (hr : rigid B) : full (design B) := by
  let M := design B
  have hv (f : ι → ℝ) (he : Mᵀ *ᵥ f = 0) : f = 0 := by
    have eq (x) : ∑ i, f i * ((B *ᵥ x) i)^2 = 0 := by
      rw [← moment3, he, zero_dotProduct]
    rcases le_total 0 (∑ i, f i) with hm|hm
    · exact hr f hm (fun x => (eq x).le)
    · exact neg_eq_zero.mp (hr (-f) (by simpa using hm) (fun x => by simp [neg_mul,eq]))
  have hi : Function.Injective Mᵀ.mulVecLin := by
    intro a b hab
    apply sub_eq_zero.mp
    exact hv _ (by rw [mulVec_sub]; exact sub_eq_zero.mpr hab)
  have ht : Function.Surjective Mᵀ.mulVecLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hn])).mp hi
  intro a b hab
  obtain ⟨f,hf⟩ := ht (a-b)
  change Mᵀ *ᵥ f = a-b at hf
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  calc
    _ = (Mᵀ *ᵥ f) ⬝ᵥ (a-b) := congrArg (· ⬝ᵥ (a-b)) hf.symm
    _ = 0 := by
      rw [mulVec_transpose,← dotProduct_mulVec,mulVec_sub,
        show M *ᵥ a = M *ᵥ b from hab,sub_self,dotProduct_zero]

theorem reduction (hf : Feasible B w) (hp : Spanning B w) (hc : ¬ CompleteSet B w) :
    ∃ (T : Finset ι) (u : ι → ℝ), T.card=6 ∧ Represents B w T u ∧
      rigid (restrict B T) ∧ full (design (restrict B T)) ∧ Spherical (restrict B T) := by
  obtain ⟨t,u,ht,hu,hm,he⟩ := Higher.moments B w hf.1
  have hr : Represents B w t u := ⟨hu,hm.trans hf.2.1,he⟩
  have h6 : t.card=6 := by
    have hn : ¬ t.card ≤ 5 := fun h => hc (short_three B hf hp hr h)
    have ht' : t.card ≤ 6 := ht
    omega
  have hn : Fintype.card (↥t) = 6 := by rw [Fintype.card_coe,h6]
  have hh : rigid (restrict B t) := by
    apply six_rigid hn (hr.feasible hf) (hr.spanning hp)
    rintro ⟨S,hs,hc'⟩
    exact hc (hr.transfer hs hc')
  exact ⟨t,u,h6,hr,hh,rigid_design hn hh,spherical_of_rigid hh⟩

theorem cone (hf : Feasible B w) (hp : Spanning B w)
    {z : V6} (hz : z ≠ 0) (he : design B *ᵥ z = 0) : CompleteSet B w := by
  by_contra hn
  obtain ⟨T,_,_,_,_,hd,_⟩ := reduction hf hp hn
  apply hz
  apply hd
  rw [mulVec_zero]
  exact funext fun i => congrFun he i.val

omit [DecidableEq ι] in
lemma rigid_positive (hn : Fintype.card ι = 6) (hr : rigid B)
    {z : V6} {d : ℝ} (hd : 0 < d) (he : ∀ i, mono3 (B i) ⬝ᵥ z = d) : positiveQuad z := by
  let M := design B
  have hv (f : ι → ℝ) (hf : Mᵀ *ᵥ f = 0) : f = 0 := by
    have eq (x) : ∑ i, f i * ((B *ᵥ x) i)^2 = 0 := by
      rw [← moment3, hf, zero_dotProduct]
    rcases le_total 0 (∑ i, f i) with hm|hm
    · exact hr f hm (fun x => (eq x).le)
    · exact neg_eq_zero.mp (hr (-f) (by simpa using hm) (fun x => by simp [neg_mul,eq]))
  have hi : Function.Injective Mᵀ.mulVecLin := by
    intro a b hab
    apply sub_eq_zero.mp
    exact hv _ (by rw [mulVec_sub]; exact sub_eq_zero.mpr hab)
  have ht : Function.Surjective Mᵀ.mulVecLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hn])).mp hi
  intro y hy
  by_contra! hl
  obtain ⟨f,hf⟩ := ht (-mono3 y)
  change Mᵀ *ᵥ f = -mono3 y at hf
  have hsum : 0 ≤ ∑ i, f i := by
    have eq : (Mᵀ *ᵥ f) ⬝ᵥ z = (∑ i, f i) * d := by
      rw [mulVec_transpose,← dotProduct_mulVec]
      simp only [dotProduct,M,mulVec,design,of_apply,sum_mul]
      exact sum_congr rfl fun i _ => congrArg (f i * ·) (he i)
    apply nonneg_of_mul_nonneg_left _ hd
    rw [← eq,hf,neg_dotProduct]
    exact neg_nonneg.mpr hl
  have hf0 := hr f hsum (fun x => by
    rw [← moment3,hf,neg_dotProduct,square_eval]
    exact neg_nonpos.mpr (sq_nonneg _))
  rw [hf0,mulVec_zero] at hf
  exact mono3_ne hy (neg_eq_zero.mp hf.symm)

theorem quadric (hf : Feasible B w) (hp : Spanning B w)
    {z : V6} {d : ℝ} (hz : z ≠ 0) (hd : 0 ≤ d) (hn : ¬ positiveQuad z)
    (he : ∀ i, mono3 (B i) ⬝ᵥ z = d) : CompleteSet B w := by
  rcases hd.eq_or_lt with e|h
  · exact cone hf hp hz (funext fun i => (he i).trans e.symm)
  by_contra hc
  obtain ⟨T,_,ht,_,hr,_⟩ := reduction hf hp hc
  exact hn (rigid_positive (by rw [Fintype.card_coe,ht]) hr h (fun i => he i.val))

#print axioms quadric
#print axioms reduction
#print axioms cone
end RA18.Equality

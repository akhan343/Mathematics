module
public import RA18.SphereShape
@[expose] public section

/-! Forcing the fourth tetrahedral line using isotropy on the positive support. -/
open Matrix Finset RA18.NearTetra
noncomputable section
namespace RA18.Sphere
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

def Line (v u : Vec) := v=u ∨ v= -u

variable {ι : Type} {A : Frame ι 3} {a b c u v : Vec}

lemma unit_line (hu : unitVec u) (hv : unitVec v) (he : (u ⬝ᵥ v)^2=1) : Line v u := by
  unfold unitVec at hu hv
  have hh := sq_eq_sq_iff_eq_or_eq_neg.mp (show (u ⬝ᵥ v)^2=(1:ℝ)^2 by simpa using he)
  rcases hh with hh|hh
  · left
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm v u,hu,hv,hh]
    norm_num
  right
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  rw [sub_neg_eq_add,add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm v u,hu,hv,hh]
  norm_num

lemma TriangleIn.all_low (h : TriangleIn A a b c) (hu : UnitFamily A) (hm : WeakMiss A)
    (hn : ¬Members A (fourthRow a b c)) (hv : Members A v) :
    (fourthRow a b c ⬝ᵥ v)^2 ≤ 1/3 := by
  have hs := h.sum (hv.unit hu)
  have hf := (formula a b c v).2.2.2
  by_contra! hgt
  have hp : 0 < P (proj a b c v 0) (proj a b c v 1) (proj a b c v 2) := by
    rw [hf] at hgt
    unfold P
    linarith only [hs,hgt]
  have hr := (h.pairs hu hm hv).rigid hs hp
  have he : (fourthRow a b c ⬝ᵥ v)^2=1 := by rw [hf]; linarith only [hr]
  rcases unit_line h.d.1 (hv.unit hu) he with rfl|rfl
  · exact hn hv
  exact hn (by simpa using hv.neg)

variable [Fintype ι] {w : ι → ℝ}

lemma saturation (h : Isotropy A w) (v : Vec) (s : ℝ) (hs : v ⬝ᵥ v=3*s)
    (hb : ∀ i, (v ⬝ᵥ A i)^2 ≤ s) (i : ι) (hi : 0 < w i) : (v ⬝ᵥ A i)^2=s := by
  apply (hb i).eq_of_not_lt
  intro ht
  have he : ∑ j, w j*(v ⬝ᵥ A j)^2 < ∑ j, w j*s :=
    sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hb j) (h.nn j))
      ⟨i,mem_univ _,mul_lt_mul_of_pos_left ht hi⟩
  simp only [pow_two,h.dot,← sum_mul,h.total,hs] at he
  exact lt_irrefl _ he

lemma force_fourth (h : TriangleIn A a b c) (hu : UnitFamily A) (hm : WeakMiss A)
    (hi : Isotropy A w) (hp : ∀ i, 0 < w i) : TetraIn A a b c := by
  refine ⟨h,?_⟩
  by_contra hn
  have hs := saturation hi (fourthRow a b c) (1/3) (by rw [h.d.1]; norm_num)
    (fun i => h.all_low hu hm hn (member A i))
  obtain ⟨i,hi⟩ := h.ma
  have he : (fourthRow a b c ⬝ᵥ a)^2=1/3 := by
    rcases hi with rfl|rfl
    · exact hs i (hp i)
    rw [dotProduct_neg,neg_sq]
    exact hs i (hp i)
  rw [dotProduct_comm,h.d.2.1] at he
  norm_num at he

theorem four_lines (hc : WeakStatement) (hu : UnitFamily A)
    (hi : Isotropy A w) (hm : WeakMiss A) : ∃ a b c, TetraIn A a b c := by
  classical
  let s := univ.filter (fun i => 0 < w i)
  let B := A.submatrix (Subtype.val : s → ι) id
  let d := fun i : s => w i.val
  have hb : UnitFamily B := fun i => hu i.val
  have hp (i : s) : 0 < d i := (mem_filter.mp i.property).2
  have hn (i : s) : 0 ≤ d i := (hp i).le
  have he : Volume.isotropic B d := by
    unfold Volume.isotropic
    have hs : ∑ i ∈ s, w i • vecMulVec (A i) (A i) = ∑ i, w i • vecMulVec (A i) (A i) := by
      refine sum_subset (subset_univ _) (fun i _ hh => ?_)
      have hw : w i=0 := le_antisymm (not_lt.mp (fun h => hh (mem_filter.mpr ⟨mem_univ _,h⟩))) (hi.nn i)
      rw [hw,zero_smul]
    rw [← sum_coe_sort] at hs
    exact hs.trans hi.cov
  have hmem : ∀ i, Members A (B i) := fun i : s => member A i.val
  have hmb := inherit_miss hmem hm
  obtain ⟨a,b,c,h⟩ := orient_regular hb hmb (hc B d hb hn he hmb)
  have hf := force_fourth h hb hmb ⟨hn,total hb he,he⟩ hp
  exact ⟨a,b,c,⟨h.toRegular,inherit_member hmem h.ma,inherit_member hmem h.mb,
    inherit_member hmem h.mc⟩,inherit_member hmem hf.md⟩

#print axioms four_lines
end RA18.Sphere

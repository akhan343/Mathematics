module
public import MF31.SevenCover
public import MF31.SevenRepeated
import all MF31.Dsmall

/-! # A triangle estimate controlling the inverse at a sparse column -/
@[expose] public section
namespace MF31.SevenGraph
open Matrix Finset
open scoped Classical
noncomputable section
local notation "V" => Fin 7
local notation "M" => Matrix V V ℝ

namespace Charge

variable {A : M} {d r g : ℝ} {s t j : V}

def val (A : M) (s t : V) : ℝ := if bad A s t then 1 else 0
def extra (A : M) (d : ℝ) (s t : V) := cost A s t - val A s t * d^2
def budget (A : M) (d : ℝ) (s : V) :=
  ∑ t, if bad A s t then extra A d s t else 0

theorem sym_val (A : M) (s t : V) : val A s t = val A t s := by
  simp only [val,bad_comm A s t]

theorem sym_extra (A : M) (d : ℝ) (s t : V) : extra A d s t = extra A d t s := by
  simp only [extra,sym_val A s t,SevenGraph.symm A s t]

theorem ne (hd : 0 < d) (ha : ∀ i, d < A i i) (hb : bad A s t) : s ≠ t := by
  rintro rfl
  exact (mul_pos (hd.trans (ha s)) (hd.trans (ha s))).not_ge hb

theorem pos_bad (hd : 0 < d) (ha : ∀ i, d < A i i) (hb : bad A s t) :
    0 < extra A d s t := by
  simp only [extra,val,hb,ite_true,one_mul,cost]
  unfold bad at hb
  linarith only [hb,mul_lt_mul_of_pos_right (ha s) hd,
    mul_lt_mul_of_pos_left (ha t) (hd.trans (ha s))]

theorem pos (h : IsP A) (hd : 0 < d) (ha : ∀ i, d < A i i) (s t : V) :
    0 ≤ extra A d s t := by
  by_cases hb : bad A s t
  · exact (pos_bad hd ha hb).le
  simpa only [extra,val,hb,ite_false,zero_mul,sub_zero] using nonneg h s t

private theorem algebra (a b c x y w p m det : ℝ)
    (hd : 0 < d) (ha : d < a) (hb : d < b) (hc : d < c)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 < w) (hp : 0 < p) (hm : a*b ≤ m)
    (hdet : 0 < det)
    (hid : p*w*det = (b*p+w)*(w*(x-a*c)+p*c*(m-a*b)) + p*y*(a*w-p*(m-a*b))) :
    w*(d^2-x-y) < d*(m-d^2)*p := by
  have ha' := hd.trans ha
  have hb' := hd.trans hb
  have hc' := hd.trans hc
  have hab : d^2 < a*b := by nlinarith
  have hac : d^2 < a*c := by nlinarith
  have hbc : d^2 < b*c := by nlinarith
  by_contra! hn
  have h₁ : b*(w*(x-a*c)+p*c*(m-a*b)) + a*w*y ≤ 0 := by
    apply nonpos_of_mul_nonpos_left _ (pow_pos hd 2)
    linarith only [mul_le_mul_of_nonneg_left hn (mul_pos (mul_pos ha' hb') hc').le,
      mul_nonneg (sub_nonneg.mpr hac.le) (mul_nonneg (mul_pos hb' hw).le hx),
      mul_nonneg (sub_nonneg.mpr hbc.le) (mul_nonneg (mul_pos ha' hw).le hy),
      mul_nonneg (sub_nonneg.mpr ha.le) (mul_nonneg
        (mul_pos (mul_pos (mul_pos hd hb') hc') hp).le (sub_nonneg.mpr (hab.le.trans hm))),
      mul_nonneg (sub_nonneg.mpr hab.le) (mul_pos (mul_pos (mul_pos (pow_pos hd 2) hb') hc') hp).le]
  have h₂ : w*(x-a*c)+p*c*(m-a*b) ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hb'
    linarith only [h₁,mul_nonneg (mul_pos ha' hw).le hy]
  linarith only [hid,mul_pos (mul_pos hp hw) hdet,mul_nonpos_of_nonneg_of_nonpos hw.le h₂,
    mul_nonpos_of_nonneg_of_nonpos hp.le h₁,
    mul_nonneg (mul_nonneg (pow_pos hp 2).le hy) (sub_nonneg.mpr hm)]

private theorem triangle (h : IsP A) (hd : 0 < d) (ha : ∀ i, d < A i i)
    (hst : bad A s t) (hsj : ¬bad A s j) (htj : ¬bad A t j) (hn : s ≠ j)
    (hp : 0 < A s j) (hq : 0 < A t j) (hu : A s t < 0) :
    -(A s t * A t j)*(d^2-extra A d s j-extra A d t j) < d*extra A d s t*A s j := by
  have hne := ne hd ha hst
  have hne' : t ≠ j := by rintro rfl; contradiction
  let f : Fin 3 ↪ V := ⟨![s,t,j], by
    intro i l e
    fin_cases i <;> fin_cases l <;> simp at e ⊢ <;> grind⟩
  have hdet := DSmall.minor_pos h f
  rw [Matrix.det_fin_three] at hdet
  simp only [submatrix_apply,show f 0 = s from rfl,show f 1 = t from rfl,
    show f 2 = j from rfl] at hdet
  simp only [extra,val,hst,hsj,htj,ite_true,ite_false,one_mul,zero_mul,sub_zero]
  refine algebra (A s s) (A t t) (A j j) _ _ _ _ _ _ hd (ha s) (ha t) (ha j)
    (nonneg h s j) (nonneg h t j) (neg_pos.mpr (mul_neg_of_neg_of_pos hu hq)) hp ?_ hdet ?_
  · unfold bad at hst
    unfold cost
    linarith
  · unfold cost
    ring

/-- A column outside every exceptional pair, or the appropriate end of
a pair both of whose endpoints meet no further exceptional pairs. -/
def Clean (A : M) (j : V) : Prop :=
  (∀ i, bad A i j → 0 ≤ A i j ∧ ∀ k, bad A i k → k = j) ∧
  ∀ i k, bad A i j → bad A k j → i = k

theorem Clean.nonnegative (hj : Clean A j) (hg : ∀ i k, ¬bad A i k → 0 < A i k)
    (i : V) : 0 ≤ A i j := by
  by_cases hb : bad A i j
  · exact (hj.1 i hb).1
  exact (hg i j hb).le

private theorem exceed (h : IsP A) (hd : 0 < d) (ha : ∀ i, d < A i i)
    (hg : ∀ i k, ¬bad A i k → 0 < A i k) (hj : Clean A j) (hn : s ≠ j)
    (hsmall : (A*A) s j ≤ d*A s j) :
    ∃ t, A s t < 0 ∧ bad A s t ∧ ¬bad A s j ∧ ¬bad A t j ∧
      d^2 < budget A d s + extra A d s j + extra A d t j := by
  have hcol := hj.nonnegative hg
  have hsj : ¬bad A s j := by
    intro hb
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ({s,j} : Finset V)ᶜ.card by
      rw [card_compl,card_pair hn,Fintype.card_fin]; decide)
    simp at hk
    have hsk := hg s k (fun e => hk.2 ((hj.1 s hb).2 k e))
    have hkj := hg k j (fun e => hk.1 (hj.2 k s e hb))
    have hall : ∀ i, 0 ≤ A s i := by
      intro i
      by_cases hi : i = j
      · rw [hi]; exact hcol _
      exact (hg _ _ (fun e => hi ((hj.1 s hb).2 i e))).le
    have ht := sum_le_sum_of_subset_of_nonneg (s := {s,k}) (subset_univ _)
      (f := fun i => A s i * A i j) (fun i _ _ => mul_nonneg (hall i) (hcol i))
    rw [sum_pair (Ne.symm hk.1)] at ht
    have := ht.trans hsmall
    linarith only [this,mul_pos hsk hkj,mul_le_mul_of_nonneg_right (ha s).le (hcol s)]
  have hsp := hg s j hsj
  have hb (i : V) : 0 ≤ if bad A s i then extra A d s i else 0 :=
    ite_nonneg (pos h hd ha s i) le_rfl
  have hex : ∃ i, A s i < 0 := by
    by_contra! h
    have ht := single_le_sum (f := fun i => A s i * A i j)
      (fun i _ => mul_nonneg (h i) (hcol i)) (mem_univ s)
    exact (mul_lt_mul_of_pos_right (ha s) hsp).not_ge (ht.trans hsmall)
  have hneg (i : V) (hi : A s i < 0) : bad A s i := by
    by_contra e
    exact hi.not_gt (hg _ _ e)
  have hbud : 0 < budget A d s := by
    obtain ⟨i,hi⟩ := hex
    refine sum_pos' (fun i _ => hb i) ⟨i,mem_univ _,?_⟩
    rw [ite_eq_left (hneg i hi)]
    exact pos_bad hd ha (hneg i hi)
  by_contra! hno
  have hsum (i : V) :
      ((if i=s then A s s*A s j else 0)+(if i=j then A s j*A j j else 0)) *
          budget A d s - d*A s j*(if bad A s i then extra A d s i else 0) ≤
      (A s i*A i j)*budget A d s := by
    by_cases hi : i = s
    · subst i
      simp only [ite_true,hn,ite_false,add_zero]
      exact sub_le_self _ (mul_nonneg (mul_pos hd hsp).le (hb s))
    by_cases hij : i = j
    · subst i
      simp only [ite_true,hi,ite_false,zero_add]
      exact sub_le_self _ (mul_nonneg (mul_pos hd hsp).le (hb j))
    simp only [hi,hij,ite_false,add_zero,zero_mul,zero_sub]
    rcases lt_or_ge (A s i) 0 with hu|hu
    · have hsi := hneg i hu
      have htj : ¬bad A i j := fun e =>
        hn ((hj.1 i e).2 s ((bad_comm A s i).mp hsi))
      have ht := triangle h hd ha hsi hsj htj hn hsp (hg i j htj) hu
      have hl := hno i hu hsi hsj htj
      rw [ite_eq_left hsi]
      linarith only [ht,mul_le_mul_of_nonpos_left hl (mul_nonpos_of_nonpos_of_nonneg hu.le (hcol i))]
    · exact (neg_nonpos.mpr (mul_nonneg (mul_pos hd hsp).le (hb i))).trans
        (mul_nonneg (mul_nonneg hu (hcol i)) hbud.le)
  have hh := sum_le_sum (s := univ) (fun i _ => hsum i)
  rw [sum_sub_distrib, ← Finset.sum_mul, sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul] at hh
  simp only [sum_ite_eq',mem_univ,ite_true] at hh
  change (A s s*A s j + A s j*A j j)*budget A d s - d*A s j*budget A d s ≤
    (A*A) s j * budget A d s at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hsmall hbud.le,
    mul_lt_mul_of_pos_right (ha s) (mul_pos hsp hbud),
    mul_lt_mul_of_pos_right (ha j) (mul_pos hsp hbud)]

private theorem exists_row (h : IsP A) (hd : 0 < d) (ha : ∀ i, d < A i i)
    (hm : mass A < 10*d^2) (hg : ∀ i k, ¬bad A i k → 0 < A i k) (j : V) :
    ∃ i, i ≠ j ∧ ∀ k, 0 ≤ A i k := by
  let w (i k : V) := if A i k < 0 then cost A i k else 0
  have hw (i k : V) : 0 ≤ w i k := by unfold w; split; exact nonneg h i k; exact le_rfl
  have hbad (i k : V) (hn : A i k < 0) : bad A i k :=
    by_contra fun e => hn.not_gt (hg i k e)
  have hw' (i k : V) : w i k + w k i ≤ cost A i k := by
    by_cases e : A i k < 0
    · have hh : ¬ A k i < 0 := fun h => (mul_pos_of_neg_of_neg e h).not_ge (hbad i k e)
      simp [w,e,hh]
    by_cases e' : A k i < 0
    · simp [w,e,e',symm A k i]
    simp [w,e,e',nonneg h i k]
  have tot : ∑ i, ∑ k, w i k < 5*d^2 := by
    have t := sum_le_sum (s := univ) fun i _ =>
      sum_le_sum (s := univ) fun k _ => hw' i k
    simp only [sum_add_distrib] at t
    rw [sum_comm (f := fun i k => w k i)] at t
    change ∑ i, ∑ k, cost A i k < 10*d^2 at hm
    linarith only [t,hm]
  by_contra! hn
  have hi : ∑ _i ∈ univ.erase j, d^2 ≤ ∑ i ∈ univ.erase j, ∑ k, w i k := by
    apply sum_le_sum
    intro i hi
    obtain ⟨k,hk⟩ := hn i (mem_erase.mp hi).1
    refine le_trans ?_ (single_le_sum (fun k _ => hw i k) (mem_univ k))
    have hb := hbad i k hk
    have he := pos_bad hd ha hb
    simp only [extra,val,hb,ite_true,one_mul] at he
    simp only [w,hk,ite_true]
    linarith
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at hi
  norm_num at hi
  linarith only [hi,tot,sum_nonneg (s := univ) (fun k _ => hw j k),sq_nonneg d]

theorem force (h : IsP A) (hd : 0 < d) (ha : ∀ i, d < A i i)
    (hm : mass A < 10*d^2) (hg : ∀ i k, ¬bad A i k → 0 < A i k)
    (hr : 0 < r) (he : A*A = d • A + r • A⁻¹ + g • 1) (hj : Clean A j) :
    ∃ s t, s ≠ j ∧ A s t < 0 ∧ bad A s t ∧ ¬bad A s j ∧ ¬bad A t j ∧
      d^2 < budget A d s + extra A d s j + extra A d t j := by
  obtain ⟨i,hi,hrow⟩ := exists_row h hd ha hm hg j
  obtain ⟨s,hs⟩ : ∃ s, A⁻¹ s j ≤ 0 := by
    by_contra! hcol
    have hh : 0 < (A*A⁻¹) i j :=
      sum_pos' (fun k _ => mul_nonneg (hrow k) (hcol k).le)
        ⟨i,mem_univ _,mul_pos (hd.trans (ha i)) (hcol i)⟩
    rw [Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr (DSmall.full_pos h).ne'),
      Matrix.one_apply_ne hi] at hh
    exact lt_irrefl _ hh
  have hn : s ≠ j := by rintro rfl; exact (DSmall.diag_pos h.inv s).not_ge hs
  have hsmall : (A*A) s j ≤ d*A s j := by
    rw [he]
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply_ne hn]
    linarith only [mul_nonpos_of_nonneg_of_nonpos hr.le hs]
  obtain ⟨t,h1,h2,h3,h4,h5⟩ := exceed h hd ha hg hj hn hsmall
  exact ⟨s,t,hn,h1,h2,h3,h4,h5⟩

end Charge
end
end MF31.SevenGraph

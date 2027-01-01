module
public import MF31.SevenSwitch
import all MF31.Dsmall

/-! # Simultaneous sign switching on all mutually positive products -/

@[expose] public section
namespace MF31.SevenGraph
open Matrix Finset
noncomputable section
local notation "V" => Fin 7
local notation "M" => Matrix V V ℝ

namespace Switching

variable {A : M} {d : ℝ} {i j k l : V}

def edge (A : M) (i j : V) := ¬bad A i j

theorem edge.rev (h : edge A i j) : edge A j i := mt (bad_comm A j i).mp h

def sg (A : M) (i j : V) : ℝ := if 0 < A i j then 1 else -1

theorem edge.pos (h : edge A i j) : 0 < A i j * A j i := lt_of_not_ge h

private theorem loop (ha : ∀ i, 0 < A i i) (i : V) : edge A i i :=
  not_le.mpr (mul_pos (ha i) (ha i))

private theorem charge (hd : 0 < d) (ha : ∀ i, d < A i i) (h : ¬edge A i j) :
    d^2 < cost A i j := by
  have hn : A i j * A j i ≤ 0 := not_not.mp h
  unfold cost
  nlinarith [mul_lt_mul_of_pos_right (ha i) hd,mul_lt_mul_of_pos_left (ha j) (hd.trans (ha i))]

private theorem estimate (h : IsP A) (S : Finset V) :
    (∑ i ∈ S, ∑ j ∈ S, cost A i j) + 2 * (∑ i ∈ Sᶜ, ∑ j ∈ S, cost A i j) ≤
      mass A := by
  have he := sum_le_sum (s := Sᶜ) (fun i _ => sum_le_sum_of_subset_of_nonneg (f := cost A i)
    (subset_univ S) (fun j _ _ => nonneg h i j))
  change _ ≤ ∑ i, ∑ j, cost A i j
  rw [← sum_add_sum_compl S]
  have h₁ : (∑ i ∈ S, ∑ j, cost A i j) =
      (∑ i ∈ S, ∑ j ∈ S, cost A i j) + (∑ i ∈ Sᶜ, ∑ j ∈ S, cost A i j) := by
    conv_rhs =>
      rhs
      rw [sum_comm]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp_rw [symm A _ i]
    exact (sum_add_sum_compl S (cost A i)).symm
  rw [h₁]
  linarith

private theorem common (h : IsP A) (hm : mass A < 10*d^2)
    (S : Finset V) (hc : S.card ≤ 4)
    (hb : 2*((S.card : ℝ)-2)*d^2 ≤ ∑ i ∈ S, ∑ j ∈ S, cost A i j) :
    ∃ x, ∑ i ∈ S, cost A x i < d^2 := by
  by_contra! h'
  have hh := sum_le_sum (s := Sᶜ) fun i _ => h' i
  have hn : (Sᶜ.card : ℝ) + S.card = 7 := by
    exact_mod_cast (show Sᶜ.card + S.card = 7 by rw [card_compl,Fintype.card_fin];omega)
  rw [sum_const,nsmul_eq_mul] at hh
  linarith only [hb,hh,estimate h S,hm,congrArg (· *d^2) hn]

private theorem sq (A : M) (i j : V) : sg A i j * sg A i j = 1 := by
  unfold sg
  split <;> norm_num

theorem edge.same (e : edge A i j) : sg A i j = sg A j i := by
  rcases mul_pos_iff.mp e.pos with h|h
  · simp [sg,h.1,h.2]
  simp [sg,not_lt.mpr h.1.le,not_lt.mpr h.2.le]

theorem edge.oriented (e : edge A i j) : 0 < sg A i j * A i j := by
  rcases mul_pos_iff.mp e.pos with h|h
  · simp [sg,h.1]
  simp [sg,not_lt.mpr h.1.le,h.1]

private theorem step (h : IsP A) (hd : 0 < d) (ha : ∀ i, d < A i i)
    (eki : edge A k i) (ekj : edge A k j) (eij : edge A i j)
    (hc : cost A k i + cost A k j ≤ d^2) : sg A k i * sg A k j = sg A i j := by
  have hi := hd.trans (ha i)
  have hj := hd.trans (ha j)
  have hk := hd.trans (ha k)
  by_cases h₁ : i = j
  · subst j; rw [sq]; simp [sg,hi]
  by_cases h₂ : k = i
  · subst i; rw [show sg A k k = 1 by simp [sg,hk],one_mul]
  by_cases h₃ : k = j
  · subst j; rw [show sg A k k = 1 by simp [sg,hk],mul_one,eki.same]
  by_contra hn
  have sign : sg A k i * sg A k j * sg A i j = -1 := by
    unfold sg at hn ⊢;split_ifs at hn ⊢ <;> norm_num at *
  have hprod {x y z u v w : ℝ} (hx : 0 < x*u) (hy : 0 < y*v)
      (hz : 0 < z*w) (hh : x*y*z = -1) : u*v*w < 0 := by
    have hp := mul_pos (mul_pos hx hy) hz
    rw [show x*u*(y*v)*(z*w) = x*y*z*(u*v*w) by ring,hh] at hp
    linarith
  have c₁ := hprod eki.oriented ekj.rev.oriented eij.oriented (by rw [←ekj.same];exact sign)
  have c₂ := hprod eki.rev.oriented ekj.oriented eij.rev.oriented
    (by rw [←eki.same,←eij.same];exact sign)
  let f : Fin 3 ↪ V := ⟨![i,j,k], by
    intro a b e
    fin_cases a <;> fin_cases b <;> simp at e ⊢ <;> grind⟩
  have hp := DSmall.minor_pos h f
  rw [Matrix.det_fin_three] at hp
  simp only [submatrix_apply,show f 0 = i from rfl,show f 1 = j from rfl,show f 2 = k from rfl] at hp
  have hbound : A j j * cost A k i + A i i * cost A k j < A i i * A j j * A k k := by
    apply lt_of_mul_lt_mul_left _ hd.le
    linarith only [mul_le_mul_of_nonneg_right (ha i).le (mul_nonneg hj.le (nonneg h k i)),
      mul_le_mul_of_nonneg_right (ha j).le (mul_nonneg hi.le (nonneg h k j)),
      mul_le_mul_of_nonneg_left hc (mul_pos hi hj).le,
      mul_lt_mul_of_pos_left (ha k) (mul_pos (mul_pos hi hj) hd)]
  unfold cost at hbound
  linarith only [hp,hbound,mul_pos eij.pos hk,c₁,c₂]

private theorem local_labels (h : IsP A) (hd : 0 < d) (ha : ∀ i, d < A i i)
    (hm : mass A < 10*d^2) (S : Finset V) (hc : S.card ≤ 4)
    (hb : 2*((S.card : ℝ)-2)*d^2 ≤ ∑ i ∈ S, ∑ j ∈ S, cost A i j) :
    ∃ s : V → ℝ, (∀ i, s i*s i = 1) ∧
      ∀ i ∈ S, ∀ j ∈ S, edge A i j → s i * s j = sg A i j := by
  obtain ⟨x,hx⟩ := common h hm S hc hb
  have he (i : V) (hi : i ∈ S) : edge A x i := by
    by_contra e
    have h₁ := single_le_sum (f := cost A x) (fun j _ => nonneg h x j) hi
    exact (charge hd ha e).not_ge (h₁.trans hx.le)
  refine ⟨sg A x,sq A x,?_⟩
  intro i hi j hj hij
  by_cases hi' : i = j
  · subst j
    rw [sq];simp [sg,hd.trans (ha i)]
  apply step h hd ha (he i hi) (he j hj) hij
  rw [← sum_pair (f := cost A x) hi']
  exact (sum_le_sum_of_subset_of_nonneg (show ({i,j} : Finset V) ⊆ S by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl <;> assumption)
    (fun l _ _ => nonneg h x l)).trans hx.le

private theorem triangle (h : IsP A) (hd : 0 < d) (ha : ∀ i, d < A i i)
    (hm : mass A < 10*d^2) (eki : edge A k i) (ekj : edge A k j) (eij : edge A i j) :
    sg A k i * sg A k j = sg A i j := by
  by_cases hi : i = j
  · subst j;rw [sq];simp [sg,hd.trans (ha i)]
  by_cases hk : k = i
  · subst i;rw [show sg A k k = 1 by simp [sg,hd.trans (ha k)],one_mul]
  by_cases hk' : k = j
  · subst j;rw [show sg A k k = 1 by simp [sg,hd.trans (ha k)],mul_one,eki.same]
  rcases le_or_gt (cost A k i + cost A k j) (d^2) with e|e
  · exact step h hd ha eki ekj eij e
  let S : Finset V := {k,i,j}
  have hm₁ : k ∉ ({i,j} : Finset V) := by simp [hk,hk']
  have hm₂ : i ∉ ({j} : Finset V) := by simp [hi]
  have hc : S.card = 3 := by simp [S,hm₁,hm₂]
  obtain ⟨s,hs,hv⟩ := local_labels h hd ha hm S (by omega) (by
    rw [hc]
    simp only [S,sum_insert hm₁,sum_insert hm₂,sum_singleton,Nat.cast_ofNat]
    rw [symm A i k,symm A j k]
    linarith only [e,nonneg h k k,nonneg h i i,nonneg h j j,nonneg h i j,nonneg h j i])
  rw [← hv _ (by simp [S]) _ (by simp [S]) eki,←hv _ (by simp [S]) _ (by simp [S]) ekj,
    ←hv _ (by simp [S]) _ (by simp [S]) eij,mul_mul_mul_comm,hs,one_mul]

private theorem four (h : IsP A) (hd : 0 < d) (ha : ∀ i, d < A i i)
    (hm : mass A < 10*d^2) (eki : edge A k i) (ekj : edge A k j)
    (eli : edge A l i) (elj : edge A l j) (hn : ¬edge A k l) :
    sg A k i * sg A k j = sg A l i * sg A l j := by
  by_cases e : edge A i j
  · rw [triangle h hd ha hm eki ekj e,triangle h hd ha hm eli elj e]
  have hloop := loop (fun x => hd.trans (ha x))
  have hkl : k ≠ l := fun eq => hn (eq ▸ hloop k)
  have hij : i ≠ j := fun eq => e (eq ▸ hloop i)
  have hki : k ≠ i := by rintro rfl; exact e ekj
  have hkj : k ≠ j := by rintro rfl; exact e eki.rev
  have hli : l ≠ i := by rintro rfl; exact e elj
  have hlj : l ≠ j := by rintro rfl; exact e eli.rev
  let S : Finset V := {k,l,i,j}
  have hm₁ : k ∉ ({l,i,j} : Finset V) := by simp [hki,hkj,hkl]
  have hm₂ : l ∉ ({i,j} : Finset V) := by simp [hli,hlj]
  have hm₃ : i ∉ ({j} : Finset V) := by simp [hij]
  have hc : S.card = 4 := by simp [S,hm₁,hm₂,hm₃]
  obtain ⟨s,hs,hv⟩ := local_labels h hd ha hm S (by omega) (by
    rw [hc]
    simp only [S,sum_insert hm₁,sum_insert hm₂,sum_insert hm₃,sum_singleton,Nat.cast_ofNat]
    rw [symm A l k,symm A j i]
    linarith only [charge hd ha hn,charge hd ha e,nonneg h k k,nonneg h l l,nonneg h i i,
      nonneg h j j,nonneg h k i,nonneg h k j,nonneg h l i,nonneg h l j,
      nonneg h i k,nonneg h i l,nonneg h j k,nonneg h j l])
  rw [← hv _ (by simp [S]) _ (by simp [S]) eki,←hv _ (by simp [S]) _ (by simp [S]) ekj,
    ←hv _ (by simp [S]) _ (by simp [S]) eli,←hv _ (by simp [S]) _ (by simp [S]) elj,
    mul_mul_mul_comm,hs,one_mul,mul_mul_mul_comm (s l),hs,one_mul]

private theorem labels (h : IsP A) (hd : 0 < d) (ha : ∀ i, d < A i i)
    (hm : mass A < 10*d^2) :
    ∃ s : V → ℝ, (∀ i, s i*s i = 1) ∧ ∀ i j, edge A i j → s i * s j = sg A i j := by
  obtain ⟨k,hk⟩ : ∃ k, ∑ i, cost A k i < 2*d^2 := by
    by_contra! hn
    have he := sum_le_sum (s := univ) fun i _ => hn i
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at he
    change (∑ i, ∑ j, cost A i j) < _ at hm
    linarith only [hm,he,sq_nonneg d]
  by_cases e : ∀ i, edge A k i
  · exact ⟨sg A k,sq A k,fun i j => triangle h hd ha hm (e i) (e j)⟩
  push Not at e
  obtain ⟨l,hl⟩ := e
  have hkl : k ≠ l := by rintro rfl; exact hl (loop (fun i => hd.trans (ha i)) k)
  have he (i : V) (hi : i ≠ l) : edge A k i := by
    by_contra h'
    have hc := (sum_le_sum_of_subset_of_nonneg (s := {i,l}) (subset_univ _)
      (f := cost A k) (fun j _ _ => nonneg h k j)).trans_lt hk
    rw [sum_pair hi] at hc
    linarith only [charge hd ha hl,charge hd ha h',hc]
  obtain ⟨x,hx⟩ := common h hm ({k,l} : Finset V) (by simp [hkl]) (by
    rw [card_insert_of_notMem (show k ∉ ({l} : Finset V) by simp [hkl]),card_singleton]
    norm_num
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => nonneg h i j)
  rw [sum_pair hkl] at hx
  have ekx : edge A k x := by
    apply edge.rev
    by_contra e
    linarith only [hx, nonneg h x l,charge hd ha e]
  have elx : edge A l x := by
    apply edge.rev
    by_contra e
    linarith only [hx, nonneg h x k,charge hd ha e]
  let s (i : V) := if i = l then sg A k x * sg A l x else sg A k i
  have hs (i : V) : s i * s i = 1 := by
    unfold s
    split
    · rw [mul_mul_mul_comm,sq,sq,one_mul]
    exact sq A k i
  refine ⟨s,hs,?_⟩
  have hl' (i : V) (hi : i ≠ l) (eli : edge A l i) : s l * s i = sg A l i := by
    have hv := four h hd ha hm ekx (he i hi) elx eli hl
    simp only [s,ite_eq_left rfl,ite_eq_right hi]
    rw [mul_right_comm,hv,mul_right_comm,sq,one_mul]
  intro i j e
  by_cases hi : i = l
  · subst i
    by_cases hj : j = l
    · subst j; rw [hs]; simp [sg,hd.trans (ha l)]
    exact hl' j hj e
  by_cases hj : j = l
  · subst j
    rw [mul_comm,e.same]
    exact hl' i hi e.rev
  simp only [s,ite_eq_right hi,ite_eq_right hj]
  exact triangle h hd ha hm (he i hi) (he j hj) e

end Switching

/-- With small total two-index minors all pairs having a strictly positive
product can simultaneously be made strictly positive by switching signs. -/
theorem balance (A : M) (h : IsP A) (d : ℝ) (hd : 0 < d) (ha : ∀ i, d < A i i)
    (hm : mass A < 10*d^2) :
    ∃ s : V → ℝ, (∀ i, s i*s i=1) ∧ ∀ i j, ¬bad A i j → 0 < s i * A i j * s j := by
  obtain ⟨s,hs,hsg⟩ := Switching.labels h hd ha hm
  refine ⟨s,hs,?_⟩
  intro i j e
  rw [mul_right_comm, hsg i j e]
  exact Switching.edge.oriented e

end
end MF31.SevenGraph

#print axioms MF31.SevenGraph.balance


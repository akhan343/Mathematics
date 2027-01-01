module
public import MF31.FiveRows
public import MF31.Symmetry
import all MF31.Dsmall

/-! # An order-seven obstruction from the second coefficient -/
@[expose] public section
namespace MF31.SevenGraph
open Matrix Finset
noncomputable section
local notation "V" => Fin 7
local notation "M" => Matrix V V ℝ

def mass (A : M) : ℝ := ∑ i, ∑ j, (A i i * A j j - A i j * A j i)

def cost (A : M) (i j : V) : ℝ := A i i * A j j - A i j * A j i

theorem symm (A : M) (i j : V) : cost A i j = cost A j i := by unfold cost; ring

theorem nonneg {A : M} (h : IsP A) (i j : V) : 0 ≤ cost A i j := by
  by_cases e : i = j
  · simp [cost,e]
  let f : Fin 2 ↪ V := ⟨![i,j], by
    intro x y he
    fin_cases x <;> fin_cases y <;> simp_all [Ne.symm e]⟩
  have hp := DSmall.minor_pos h f
  rw [Matrix.det_fin_two] at hp
  exact hp.le

variable {A : M} {d : ℝ}
private theorem anchor (hd : 0 < d) (hm : mass A ≤ 6*d^2) :
    ∃ k, ∑ j, cost A k j < d^2 := by
  by_contra! he
  have hh := sum_le_sum (s := univ) fun i _ => he i
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hh
  change 7*d^2 ≤ mass A at hh
  nlinarith [sq_pos_of_pos hd]

private theorem orient (h : IsP A) (hd : 0 < d) (ha : ∀ i, d < A i i)
    (k : V) (hk : ∑ j, cost A k j < d^2) (r : ℝ) :
    ∃ B : M, IsP B ∧ (B - r • 1).rank ≤ (A - r • 1).rank ∧
      (∀ i, B i i = A i i) ∧ cost B = cost A ∧
      ∀ i, 0 < B k i ∧ 0 < B i k := by
  let s (i : V) : ℝ := if 0 < A k i then 1 else -1
  let D := diagonal s
  let B := D * A * D
  have hsq (i : V) : s i * s i = 1 := by unfold s; split <;> norm_num
  have hk' : s k = 1 := by simp [s,hd.trans (ha k)]
  have hi : D * D = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [D,Matrix.one_apply,hij,hsq]
  have he (i j : V) : B i j = s i * A i j * s j := by
    simp [B,D,mul_diagonal,diagonal_mul]
  have diag (i : V) : B i i = A i i := by rw [he,mul_right_comm,hsq,one_mul]
  refine ⟨B,h.of_intertwining D ?_ ?_ ?_,?_,diag,?_,?_⟩
  · intro x y hxy
    simpa only [mulVec_mulVec,hi,one_mulVec] using congrArg D.mulVec hxy
  · intro i j l hij hil
    simp [D,diagonal_apply] at hij hil
    grind
  · unfold B
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hi,one_mul]
  · have eq : B - r • 1 = D * (A - r • 1) * D := by
      rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,mul_one,Matrix.smul_mul,hi]
    rw [eq]
    exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  · funext i j
    unfold cost
    rw [diag,diag,he,he]
    linear_combination -A i j * A j i * s j^2 * hsq i - A i j * A j i * hsq j
  · intro i
    have hh := (single_le_sum (f := cost A k) (fun j _ => nonneg h k j) (mem_univ i)).trans_lt hk
    unfold cost at hh
    have hp : 0 < A k i * A i k := by
      nlinarith [mul_lt_mul_of_pos_right (ha k) hd,mul_lt_mul_of_pos_left (ha i) (hd.trans (ha k))]
    rw [he,he,hk',one_mul,mul_one]
    rcases mul_pos_iff.mp hp with hh|hh
    · simp [s,hh.1,hh.2]
    · simp [s,not_lt.mpr hh.1.le,hh.1,hh.2]


private theorem opposite (h : IsP A) (hd : 0 < d) (ha : ∀ i, d < A i i)
    (k : V) (hk : ∑ j, cost A k j < d^2) (he : ∀ i, 0 < A k i ∧ 0 < A i k)
    (i j : V) (hn : A i j ≤ 0) : 0 < A j i := by
  by_contra! hn'
  have hij : i ≠ j := by rintro rfl; exact hn.not_gt (hd.trans (ha i))
  have hik : i ≠ k := by rintro rfl; exact hn.not_gt (he j).1
  have hjk : j ≠ k := by rintro rfl; exact hn.not_gt (he i).2
  let f : Fin 3 ↪ V := ⟨![i,j,k], by
    intro a b e
    fin_cases a <;> fin_cases b <;> simp at e ⊢ <;> grind⟩
  have hp := DSmall.minor_pos h f
  rw [Matrix.det_fin_three] at hp
  simp only [submatrix_apply,show f 0 = i from rfl,show f 1 = j from rfl,show f 2 = k from rfl] at hp
  have hc := (sum_le_sum_of_subset_of_nonneg (s := {i,j}) (subset_univ _)
    (f := cost A k) (fun j _ _ => nonneg h k j)).trans_lt hk
  rw [sum_pair hij] at hc
  have hi := hd.trans (ha i)
  have hj := hd.trans (ha j)
  have hk' := hd.trans (ha k)
  have h1 : A j j * cost A k i + A i i * cost A k j < A i i * A j j * A k k := by
    apply lt_of_mul_lt_mul_left _ hd.le
    linarith only [mul_le_mul_of_nonneg_right (ha i).le (mul_nonneg hj.le (nonneg h k i)),
      mul_le_mul_of_nonneg_right (ha j).le (mul_nonneg hi.le (nonneg h k j)),
      mul_lt_mul_of_pos_left hc (mul_pos hi hj),
      mul_lt_mul_of_pos_left (ha k) (mul_pos (mul_pos hi hj) hd)]
  unfold cost at h1
  linarith only [hp,h1,mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hn hn') hk'.le,
    mul_nonpos_of_nonpos_of_nonneg hn (mul_pos (he j).2 (he i).1).le,
    mul_nonpos_of_nonpos_of_nonneg hn' (mul_pos (he i).2 (he j).1).le]

private theorem many (h : IsP A) (hd : 0 < d) (ha : ∀ i, d < A i i)
    (hm : mass A ≤ 6*d^2) (he : ∀ i j, A i j ≤ 0 → 0 < A j i) :
    ∃ J : Finset V, J.card = 5 ∧ ∀ i ∈ J, ∀ j, 0 < A i j := by
  classical
  let w (i j : V) := if A i j ≤ 0 then cost A i j else 0
  have hw (i j : V) : 0 ≤ w i j := by unfold w; split; exact nonneg h i j; exact le_rfl
  have hw' (i j : V) : w i j + w j i ≤ cost A i j := by
    by_cases e : A i j ≤ 0
    · simp [w,e,not_le.mpr (he i j e)]
    by_cases e' : A j i ≤ 0
    · simp [w,e,e',symm A j i]
    simp [w,e,e',nonneg h i j]
  have tot : ∑ i, ∑ j, w i j ≤ 3*d^2 := by
    have t := sum_le_sum (s := univ) fun i _ =>
      sum_le_sum (s := univ) fun j _ => hw' i j
    simp only [sum_add_distrib] at t
    rw [sum_comm (f := fun i j => w j i)] at t
    change ∑ i, ∑ j, cost A i j ≤ 6*d^2 at hm
    linarith only [t,hm]
  let S := univ.filter fun i => ∃ j, A i j ≤ 0
  have hc : S.card < 3 := by
    by_contra! hc
    have hne : S.Nonempty := card_pos.mp (by omega)
    have hh : ∑ _i ∈ S, d^2 < ∑ i ∈ S, ∑ j, w i j := by
      apply sum_lt_sum_of_nonempty hne
      intro i hi
      obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
      apply lt_of_lt_of_le _ (single_le_sum (fun l _ => hw i l) (mem_univ j))
      simp only [w,hj,ite_true,cost]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hj (he i j hj).le,
        mul_lt_mul_of_pos_right (ha i) hd,mul_lt_mul_of_pos_left (ha j) (hd.trans (ha i))]
    have hh' := hh.trans_le ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => sum_nonneg (fun j _ => hw i j))).trans tot)
    simp only [sum_const,nsmul_eq_mul] at hh'
    have hn : (3 : ℝ) ≤ S.card := by exact_mod_cast hc
    nlinarith [mul_le_mul_of_nonneg_right hn (sq_nonneg d)]
  have hcs : 5 ≤ Sᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
  obtain ⟨J,hs,hj⟩ := exists_subset_card_eq hcs
  refine ⟨J,hj,fun i hi j => lt_of_not_ge fun hn => ?_⟩
  exact (mem_compl.mp (hs hi)) (mem_filter.mpr ⟨mem_univ i,j,hn⟩)


/-- A large eigenspace is incompatible with small total second minors
and an upper bound for the trace relative to the least diagonal. -/
theorem impossible (A : M) (h : IsP A) (r d : ℝ) (hr : 0 < r) (hd : 0 < d)
    (rk : (A - r • 1).rank ≤ 4) (ha : ∀ i, d < A i i)
    (ht : A.trace ≤ r + 2*d) (hm : mass A ≤ 6*d^2) : False := by
  obtain ⟨k,hk⟩ := anchor hd hm
  obtain ⟨B,hB,hR,hD,hC,hE⟩ := orient h hd ha k hk r
  have hb (i) : d < B i i := by rw [hD]; exact ha i
  have hM : mass B ≤ 6*d^2 := by
    change ∑ i, ∑ j, cost B i j ≤ _
    rw [hC]
    exact hm
  rw [← hC] at hk
  obtain ⟨J,hJ,hp⟩ := many hB hd hb hM (opposite hB hd hb k hk hE)
  have hc : Jᶜ.card = 2 := by rw [card_compl,Fintype.card_fin,hJ]
  have hne : Jᶜ.Nonempty := card_pos.mp (by omega)
  refine no_five_rows B hB r hr (hR.trans rk) J hJ (fun i hi j => (hp i hi j).le) ?_ ?_
  · obtain ⟨j,hj⟩ := hne
    exact fun i hi => ⟨j, mem_compl.mp hj,hp i hi j⟩
  · have ht' : (∑ i ∈ J, B i i) + (∑ i ∈ Jᶜ, B i i) ≤ r + 2*d := by
      rw [sum_add_sum_compl]
      simp_rw [hD]
      exact ht
    have hc' : (∑ _i ∈ Jᶜ, d) < ∑ i ∈ Jᶜ, B i i :=
      sum_lt_sum_of_nonempty hne fun i _ => hb i
    rw [sum_const,hc,nsmul_eq_mul,Nat.cast_ofNat] at hc'
    linarith

end
end MF31.SevenGraph

#print axioms MF31.SevenGraph.impossible


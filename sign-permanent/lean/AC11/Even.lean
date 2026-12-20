module
public import AC11.Cuts
public import Mathlib.Tactic.LinearCombination

/-! The path contracts to a product of independent two- and four-column sums. -/
@[expose] public section
namespace AC11.Path
open Finset Equiv
noncomputable section
variable {t : ℕ}

theorem node_zero (x : State t) : node x 0 = U x.1 := by simp [node]
theorem node_end (x : State t) : node x (t+1) = V x.1 := by
  have he (j : Fin t) : t ≠ j.val := j.isLt.ne'
  simp [node,he]

theorem node_in (x : State t) (j : Fin t) : node x (j.val+1) = pairX (x.2 j) := by
  simp [node,j.isLt.ne,Fin.val_inj]

theorem edge_product (x : State t) :
    (∏ i, mixed x i) = (-2)^(t+1) * U x.1 * V x.1 * ∏ i, pairX (x.2 i)^2 := by
  have hp : (∏ i ∈ range t, node x (i+1)) = ∏ j : Fin t, pairX (x.2 j) := by
    rw [← Fin.prod_univ_eq_prod_range (fun i => node x (i+1))]
    simp only [node_in]
  have hl : (∏ i : Fin (t+1), node x i) = (∏ j, pairX (x.2 j)) * U x.1 := by
    rw [Fin.prod_univ_eq_prod_range,prod_range_succ',node_zero,hp]
  have hr : (∏ i : Fin (t+1), node x (i.val+1)) = (∏ j, pairX (x.2 j)) * V x.1 := by
    rw [Fin.prod_univ_eq_prod_range (fun i => node x (i+1)),prod_range_succ,node_end,hp]
  simp only [mixed,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,hl,hr,prod_pow]
  ring

theorem no_rest (x : State t) :
    total x * (∏ j, pairX (x.2 j)^2) = T x.1 * (∏ j, pairX (x.2 j)^2) := by
  by_cases h : ∃ j, pairX (x.2 j) = 0
  · obtain ⟨j,hj⟩ := h
    have hz : (∏ j, pairX (x.2 j)^2) = 0 := prod_eq_zero (mem_univ j) (by simp [hj])
    simp [hz]
  have hz (j : Fin t) : pairT (x.2 j) = 0 := by
    have hn : pairX (x.2 j) ≠ 0 := fun hj => h ⟨j,hj⟩
    unfold pairT
    unfold pairX at hn
    cases he : x.2 j true <;> cases hf : x.2 j false <;> simp [he,hf,bitSign] at *
  simp [total,hz]

def largeFactor (a : H → Bool) := polar a * E a * T a * U a * V a
def smallFactor (b : Bool → Bool) := pairedWeight b * pairX b^2

theorem large_sum : ∑ a : H → Bool, largeFactor a = 128 := by
  decide +kernel

theorem small_sum : ∑ b : Bool → Bool, smallFactor b = -8 := by
  decide +kernel

theorem contracted (x : State t) :
    W x * (-E x.1) * total x * (∏ i, mixed x i) =
      -((-2)^(t+1)) * largeFactor x.1 * ∏ j, smallFactor (x.2 j) := by
  rw [edge_product]
  simp only [largeFactor,smallFactor,W,prod_mul_distrib]
  linear_combination -(polar x.1 * (∏ j, pairedWeight (x.2 j)) * E x.1 *
    (-2)^(t+1) * U x.1 * V x.1) * no_rest x

theorem full_sum (t : ℕ) :
    (∑ x : State t, W x * (-E x.1) * total x * ∏ i, mixed x i) =
    2^size t * 2^size t := by
  have hs : (∑ f : Fin t → Bool → Bool, ∏ j, smallFactor (f j)) = (-8)^t := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin t => Bool → Bool) (fun _ b => smallFactor b)]
    simp [small_sum]
  simp only [contracted,Fintype.sum_prod_type,← mul_sum,hs,← sum_mul,large_sum]
  rw [size,pow_succ,pow_add (2 : ℤ),pow_mul]
  have hm : (-2 : ℤ)^t * (-8)^t = (2^2 : ℤ)^t * (2^2)^t := by
    rw [← mul_pow,← mul_pow]; norm_num
  linear_combination 256 * hm

theorem path_per (t : ℕ) : per (matrix t) = 2^size t := by
  apply mul_left_cancel₀ (pow_ne_zero (size t) (by decide : (2 : ℤ) ≠ 0))
  rw [← projected,full_sum]

theorem even_value (t : ℕ) (ht : 0 < t) : (2 : ℤ)^size t ∈ positiveValues (size t) :=
  ⟨by positivity,matrix t,signed ht,path_per t⟩

theorem even_upper {n : ℕ} (hn : 6 ≤ n) (he : Even n) : (2 : ℤ)^n ∈ positiveValues n := by
  obtain ⟨k,hk⟩ := he
  have hh : size (k-2) = n := by unfold size; omega
  rw [← hh]
  exact even_value _ (by omega)

end
end AC11.Path

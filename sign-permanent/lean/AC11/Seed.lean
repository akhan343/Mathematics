module
public import AC11.Even

/-! A seed matrix with a distinguished column. Scaling its first column
by two accounts for the nonzero evaluations of the four-column block. -/
@[expose] public section
namespace AC11.Seed
open Finset Equiv Path
noncomputable section
variable {m t : ℕ}

abbrev Tail (m : ℕ) := Fin m → Bool
def fill (A : Mat (m+1)) (y : Tail m) (z : ℤ) :=
  ∏ i, (A i 0 * z + ∑ j, A i j.succ * bitSign (y j))

def twice (A : Mat (m+1)) : Mat (m+1) :=
  Matrix.of fun i j => (if j = 0 then 2 else 1) * A i j

theorem per_twice (A : Mat (m+1)) : per (twice A) = 2*per A := by
  simp only [per,twice,Matrix.of_apply,prod_mul_distrib,mul_sum]
  apply sum_congr rfl
  intro σ _
  have hh := Equiv.prod_comp σ (fun j => if j = 0 then (2 : ℤ) else 1)
  rw [hh,Fin.prod_univ_succ]
  simp

theorem tail_sum (A : Mat (m+1)) :
    (∑ y : Tail m, polar y * (fill A y 2 - fill A y (-2))) =
    2^(m+1) * (2*per A) := by
  rw [← per_twice,← glynn]
  symm
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool)),
    Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  simp only [Fin.consEquiv,Equiv.coe_fn_mk,polar,Fin.prod_univ_succ,Fin.cons_zero,
    Fin.cons_succ,Fin.sum_univ_succ,twice,Matrix.of_apply,ite_true,Fin.succ_ne_zero,
    ite_false,bitSign, Bool.false_eq_true, one_mul, mul_one]
  simp only [fill,Fin.prod_univ_succ,bitSign]
  ring_nf

def anchorWeight (a : H → Bool) := polar a * E a * U a * V a

theorem anchor_sum (f : ℤ → ℤ) :
    (∑ a : H → Bool, anchorWeight a * f (T a)) = 32 * (f 2 - f (-2)) := by
  have hc : ∀ a : H → Bool, anchorWeight a = 0 ∨ T a = 2 ∨ T a = -2 := by decide +kernel
  have ha : (∑ a : H → Bool, if T a = 2 then anchorWeight a else 0) = 32 := by decide +kernel
  have hb : (∑ a : H → Bool, if T a = -2 then anchorWeight a else 0) = -32 := by decide +kernel
  have he (a : H → Bool) : anchorWeight a * f (T a) =
      (if T a = 2 then anchorWeight a else 0) * f 2 +
      (if T a = -2 then anchorWeight a else 0) * f (-2) := by
    rcases hc a with h|h|h <;> simp [h]
  simp only [he,sum_add_distrib,← sum_mul,ha,hb]
  ring

def combined (A : Mat (m+1)) (y : Tail m) (x : State t) := fill A y (total x)

theorem anchor_product (A : Mat (m+1)) (y : Tail m) (x : State t) :
    W x * (-E x.1) * combined A y x * (∏ i, mixed x i) =
    -((-2)^(t+1)) * (anchorWeight x.1 * fill A y (T x.1)) * ∏ j, smallFactor (x.2 j) := by
  rw [edge_product]
  simp only [combined,smallFactor,anchorWeight,W,prod_mul_distrib,prod_pow]
  by_cases h : ∃ j, pairX (x.2 j) = 0
  · obtain ⟨j,hj⟩ := h
    have hz : (∏ j, pairX (x.2 j)^2) = 0 :=
      prod_eq_zero (mem_univ j) (by simp [hj])
    rw [prod_pow] at hz
    simp [hz]
  have hz (j : Fin t) : pairT (x.2 j) = 0 := by
    have hn : pairX (x.2 j) ≠ 0 := fun hj => h ⟨j,hj⟩
    unfold pairT
    unfold pairX at hn
    cases he : x.2 j true <;> cases hf : x.2 j false <;> simp [he,hf,bitSign] at *
  simp only [total,hz,sum_const_zero,add_zero]
  ring

theorem end_sum (A : Mat (m+1)) (t : ℕ) :
    (∑ y : Tail m, polar y * ∑ x : State t,
      W x * (-E x.1) * combined A y x * ∏ i, mixed x i) =
    2^(size t+m) * (2^size t * per A) := by
  have hs : (∑ f : Fin t → Bool → Bool, ∏ j, smallFactor (f j)) = (-8)^t := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin t => Bool → Bool) (fun _ b => smallFactor b)]
    simp [small_sum]
  have he (y : Tail m) :
      polar y * (∑ x : State t, W x * (-E x.1) * combined A y x * ∏ i, mixed x i) =
      (-((-2)^(t+1)) * 32 * (-8)^t) * (polar y * (fill A y 2 - fill A y (-2))) := by
    simp only [anchor_product,Fintype.sum_prod_type,← mul_sum,hs,← sum_mul,anchor_sum]
    ring
  rw [sum_congr rfl (fun y _ => he y),← mul_sum,tail_sum]
  have hm : (-2 : ℤ)^t * (-8)^t = (2^2 : ℤ)^t * (2^2)^t := by
    rw [← mul_pow,← mul_pow]; norm_num
  simp only [size,pow_add,pow_mul,pow_one]
  linear_combination 256 * (2:ℤ)^m * per A * hm

end
end AC11.Seed

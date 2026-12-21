module
public import SP03.CentreConvolution
public import SP03.TwoCentre

/-! Multiplicative lower estimates for the central rank polynomial.
This file uses only unconditional rank-two input. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Polynomial
variable {m n : ℕ}

def rankForm {R : Type} [CommSemiring R] (A : Fin (m+1) → ℕ) (x t : R) :=
  ∑ i, (A i : R) * x^i.val * t^(m-i.val)

theorem rankForm_mul {R : Type} [CommSemiring R]
    (A : Fin (m+1) → ℕ) (B : Fin (n+1) → ℕ) (x t : R) :
    rankForm (m:=m+n) (fun k => convolution A B k.val) x t =
      rankForm A x t * rankForm B x t := by
  unfold rankForm convolution
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_mul, Finset.sum_mul,
    ite_mul,zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let l : Fin (m+n+1) := ⟨i.val+j.val,by omega⟩
  have e (k : Fin (m+n+1)) : i.val+j.val=k.val ↔ l=k := by rw [Fin.ext_iff]
  simp_rw [e]
  rw [Fintype.sum_ite_eq]
  have z : m+n-l.val = (m-i.val)+(n-j.val) := by dsimp [l]; omega
  rw [z,show l.val=i.val+j.val from rfl,pow_add,pow_add]
  ring

theorem convolution_mono {A C : Fin (m+1) → ℕ} {B D : Fin (n+1) → ℕ}
    (a : ∀ i, A i ≤ C i) (b : ∀ j, B j ≤ D j) (r : ℕ) :
    convolution A B r ≤ convolution C D r := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  split
  · exact Nat.mul_le_mul (a i) (b j)
  · exact le_rfl

def pairProfile : (m : ℕ) → Fin (m+1) → ℕ
  | 0 => counts 0
  | 1 => counts 1
  | m+2 => fun i => convolution (pairProfile m) (counts 2) i.val

theorem pairProfile_le (m : ℕ) (i : Fin (m+1)) : pairProfile m i ≤ centreCount m i.val := by
  induction m using Nat.twoStepInduction with
  | zero => exact le_rfl
  | one => exact le_rfl
  | more m ih _ =>
    rw [pairProfile]
    exact le_trans (convolution_mono (C:=counts m) ih (fun _ => le_rfl) _)
      (centre_convolution m 2 i.val)

theorem pairProfile_form {R : Type} [CommSemiring R] (m : ℕ) (x t : R) :
    rankForm (pairProfile m) x t =
      (t^2+4*x*t+12*x^2)^(m/2) * (t+2*x)^(m%2) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [pairProfile,counts,rankForm, (end_counts 0).1]
  | one =>
    norm_num [pairProfile,counts,rankForm,Fin.sum_univ_succ,(end_counts 1).1,(end_counts 1).2]
  | more m ih _ =>
    have v : rankForm (counts 2) x t = t^2+4*x*t+12*x^2 := by
      norm_num [counts,rankForm,Fin.sum_univ_succ,(end_counts 2).1,(end_counts 2).2,two_centre_two,add_assoc]
    rw [pairProfile,rankForm_mul,ih,v,show (m+2)/2=m/2+1 by omega,
      show (m+2)%2=m%2 by omega,pow_succ]
    ring

theorem rankForm_coeff (A : Fin (m+1) → ℕ) (i : Fin (m+1)) :
    (rankForm A (X : Polynomial ℕ) 1).coeff i.val=A i := by
  simp only [rankForm,one_pow,mul_one,finsetSum_coeff,← C_eq_natCast,coeff_C_mul_X_pow,
    Fin.val_inj]
  simp

theorem coefficient_lower (m r : ℕ) (h : r ≤ m) :
    (((1+4*X+12*X^2)^(m/2) * (1+2*X)^(m%2) : Polynomial ℕ).coeff r) ≤ centreCount m r := by
  have e := pairProfile_form m (X : Polynomial ℕ) 1
  simp only [one_pow,mul_one] at e
  rw [← e,rankForm_coeff _ (⟨r,by omega⟩ : Fin (m+1))]
  exact pairProfile_le m _

theorem centre_four_paired :
    40 ≤ centreCount 4 2 ∧ 96 ≤ centreCount 4 3 ∧ 144 ≤ centreCount 4 4 := by
  have t (r) := centre_convolution 2 2 r
  have f := t 2
  have g := t 3
  have h := t 4
  norm_num [convolution,counts,Fin.sum_univ_succ,(end_counts 2).1,(end_counts 2).2,
    two_centre_two] at f g h
  exact ⟨f,g,h⟩

end SP03.Series
end

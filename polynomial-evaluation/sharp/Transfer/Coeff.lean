module
public import Transfer.Syntax

/-! Coefficients and signs at infinity with specialization-dependent degree. -/
@[expose] public section
namespace MF25.QE
open Polynomial

variable {σ : Type}
def E.sum (f : ℕ → E σ) : ℕ → E σ
  | 0 => 0
  | k+1 => E.sum f k + f k

@[simp] theorem E.eval_sum (v : σ → ℝ) (f : ℕ → E σ) (k : ℕ) :
    E.eval v (E.sum f k) = ∑ i ∈ Finset.range k, E.eval v (f i) := by
  induction k with
  | zero => simp [E.sum]
  | succ k ih => simp [E.sum,ih,Finset.sum_range_succ]

namespace U
def coeff : U σ → ℕ → E σ
  | .C e, i => if i = 0 then e else 0
  | .X, i => if 1 = i then 1 else 0
  | .add a b, i => coeff a i + coeff b i
  | .neg a, i => -coeff a i
  | .mul a b, i => E.sum (fun j => coeff a j * coeff b (i-j)) (i+1)
  | .deriv a, i => coeff a (i+1) * E.int (i+1 : ℕ)

theorem eval_coeff (v : σ → ℝ) (p : U σ) (i : ℕ) :
    E.eval v (coeff p i) = (eval v p).coeff i := by
  induction p generalizing i with
  | C e => by_cases h : i = 0 <;> simp [coeff,coeff_C,h]
  | X => simp [coeff,coeff_X,apply_ite]
  | add a b ha hb => simp [coeff,ha,hb]
  | neg a ha => simp [coeff,ha]
  | mul a b ha hb =>
    rw [eval,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [coeff,ha,hb]
  | deriv a ha => simp [coeff,coeff_derivative,ha]

def bound : U σ → ℕ
  | .C _ => 0
  | .X => 1
  | .add a b => max (bound a) (bound b)
  | .neg a => bound a
  | .mul a b => bound a + bound b
  | .deriv a => bound a - 1

theorem le_bound (v : σ → ℝ) (p : U σ) : (eval v p).natDegree ≤ bound p := by
  induction p with
  | C e => simp [bound]
  | X => simp [bound]
  | add a b ha hb => rw [eval,bound]; exact (natDegree_add_le _ _).trans (max_le_max ha hb)
  | neg a ha => simpa [bound] using ha
  | mul a b ha hb => rw [eval,bound]; exact natDegree_mul_le.trans (Nat.add_le_add ha hb)
  | deriv a ha => rw [eval,bound]; exact (natDegree_derivative_le _).trans (Nat.sub_le_sub_right ha _)

def scan (p : U σ) : ℕ → Tree σ (ℕ × SignType)
  | 0 => .branch (coeff p 0) fun s => .leaf (0,s)
  | k+1 => .branch (coeff p (k+1)) fun s => if s = 0 then scan p k else .leaf (k+1,s)

def degreeSign (p : U σ) := scan p p.bound

theorem eval_scan (v : σ → ℝ) (p : U σ) (i : ℕ) (hi : (eval v p).natDegree ≤ i) :
    Tree.eval v (scan p i) =
      ((eval v p).natDegree, SignType.sign (eval v p).leadingCoeff) := by
  induction i with
  | zero =>
    rw [scan,Tree.eval,Tree.eval,eval_coeff,← coeff_natDegree, Nat.eq_zero_of_le_zero hi]
  | succ k ih =>
    rw [scan,Tree.eval,eval_coeff]
    split
    · rename_i h
      apply ih
      have hz := sign_eq_zero_iff.mp h
      by_contra! gt
      have eq : (eval v p).natDegree = k+1 := by omega
      rw [← eq,coeff_natDegree] at hz
      have hh := leadingCoeff_eq_zero.mp hz
      simp [hh] at gt
    · rename_i h
      have eq := natDegree_eq_of_le_of_coeff_ne_zero hi (sign_ne_zero.mp h)
      rw [Tree.eval,← coeff_natDegree,eq]

@[simp] theorem eval_degreeSign (v : σ → ℝ) (p : U σ) :
    Tree.eval v (degreeSign p) =
      ((eval v p).natDegree, SignType.sign (eval v p).leadingCoeff) :=
  eval_scan v p p.bound (le_bound v p)

end U
end MF25.QE

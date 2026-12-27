module
public import Transfer.LineBasic

/-!
A singleton quadratic needs only the sign of the leading coefficient and the
discriminant. The signs are read from the tail, roots and vertex.
-/
@[expose] public section
namespace MF25.QE.Line
open Polynomial SignType
variable {σ : Type}

theorem quadratic_eval {p : ℝ[X]} (h : p.natDegree = 2) (x : ℝ) :
    p.eval x = p.coeff 2 * (x*x) + p.coeff 1 * x + p.coeff 0 := by
  rw [eval_eq_sum_range,h]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  ring

def quadraticTest (a d : SignType) (g : SignType → Bool) : Bool :=
  g a || ((decide (0 ≤ d) && g 0) || (decide (d = 1) && g (-a)))

theorem quadratic_iff {p : ℝ[X]} (h : p.natDegree = 2) (g : SignType → Bool) :
    quadraticTest (sign p.leadingCoeff) (sign (discrim (p.coeff 2) (p.coeff 1) (p.coeff 0))) g
      = true ↔ ∃ x, g (sign (p.eval x)) = true := by
  let a := p.coeff 2
  let b := p.coeff 1
  let c := p.coeff 0
  have ha : a ≠ 0 := by
    unfold a
    rw [← h,coeff_natDegree,leadingCoeff_ne_zero]
    intro hz
    simp [hz] at h
  have hl : p.leadingCoeff = a := by rw [leadingCoeff,h]
  have he (x : ℝ) : 4*(a*p.eval x) + discrim a b c = (2*a*x+b)^2 := by
    rw [quadratic_eval h]
    unfold a b c discrim
    ring
  have hs (x : ℝ) : sign (p.eval x) = sign a * sign (a*p.eval x) := by
    rw [← sign_mul,← mul_assoc,sign_mul,sign_pos (mul_self_pos.mpr ha),one_mul]
  simp only [quadraticTest,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,sign_nonneg_iff,
    sign_eq_one_iff,hl]
  constructor
  · rintro (ht|⟨hd,hz⟩|⟨hd,hm⟩)
    · obtain ⟨B,hB⟩ := p.exists_sign_atTop
      exact ⟨B+1,by rw [hB _ (by linarith),hl]; exact ht⟩
    · obtain ⟨x,hx⟩ := exists_quadratic_eq_zero ha ⟨_,(Real.mul_self_sqrt hd).symm⟩
      exact ⟨x,by rw [quadratic_eval h,hx,sign_zero]; exact hz⟩
    · let x := -b / (2*a)
      have hv : 2*a*x+b = 0 := by unfold x; field_simp; ring
      have ha' := he x
      rw [hv] at ha'
      have neg : a*p.eval x < 0 := by linarith
      exact ⟨x,by rw [hs,sign_neg neg,mul_neg_one]; exact hm⟩
  · rintro ⟨x,hx⟩
    rcases lt_trichotomy (a*p.eval x) 0 with ht|hz|ht
    · have hd : 0 < discrim a b c := by nlinarith [he x, sq_nonneg (2*a*x+b)]
      rw [hs,sign_neg ht,mul_neg_one] at hx
      exact Or.inr (Or.inr ⟨hd,hx⟩)
    · have hd : 0 ≤ discrim a b c := by nlinarith [he x, sq_nonneg (2*a*x+b)]
      rw [hs,hz,sign_zero,mul_zero] at hx
      exact Or.inr (Or.inl ⟨hd,hx⟩)
    · rw [hs,sign_pos ht,mul_one] at hx
      exact Or.inl hx

def quadratic (p : U σ) (a : SignType) (g : SignType → Bool) : Tree σ Bool :=
  .branch (p.coeff 1 * p.coeff 1 - .int 4 * p.coeff 2 * p.coeff 0)
    fun d => .leaf (quadraticTest a d g)

theorem eval_quadratic (v : σ → ℝ) (p : U σ) (h : (U.eval v p).natDegree = 2)
    (g : SignType → Bool) :
    Tree.eval v (quadratic p (sign (U.eval v p).leadingCoeff) g) = true ↔
      ∃ x, g (sign ((U.eval v p).eval x)) = true := by
  simp only [quadratic,Tree.eval,E.eval_sub,E.eval,U.eval_coeff]
  norm_num
  simpa only [discrim,pow_two] using quadratic_iff h g

end MF25.QE.Line

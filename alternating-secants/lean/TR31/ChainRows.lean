module
public import TR31.ChainEnvelope
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Certify a whole interval of possible cut dimensions at once. -/
@[expose] public section
namespace TR31.Large

set_option maxHeartbeats 3500000

def RowEnvelope (p b c g v w : ℕ) : Prop :=
  let F := p.factorial
  let U := 2*b
  let G := g*v^(p-1)
  (b+1).ascFactorial p+F*(b*(2*p*b*(c*U+U))) ≤ b*(p*(b+1).ascFactorial (p-1)) ∧
    F*(p*b*(w*b)^(p-1) +
      G*(p*(p*U*(3*(p*b+1))+U*(c*U+U))+((p-1)*b)^2*((p-1)*b))) ≤
    G*p*b.ascFactorial p

theorem RowEnvelope.apply {p b c g v w s q : ℕ} (hp : 4 ≤ p)
    (hh : RowEnvelope p b c g v w) (hg : 0 < g) (hv : 0 < v) (hn : p+q ≤ 2*b)
    (hr : v*(p+q) ≤ w*b) (hs : s*g ≤ (p+q)^(p-1)) :
    StepSize p b s (p*q+1) (p+q) (c*(p+q)) := by
  let F := p.factorial
  let G := g*v^(p-1)
  let U := 2*b
  have hf : 0 < F := Nat.factorial_pos p
  have he : 0 < G := Nat.mul_pos hg (Nat.pow_pos hv)
  have es : s*G ≤ (w*b)^(p-1) := by
    unfold G
    rw [← mul_assoc]
    apply le_trans (Nat.mul_le_mul_right _ hs)
    rw [← mul_pow,mul_comm (p+q)]
    exact Nat.pow_le_pow_left hr _
  have ed : p*q+1 ≤ p*U := by
    unfold U
    nlinarith only [Nat.mul_le_mul_left p hn,Nat.mul_le_mul hp hp]
  have hm : (b+1).ascFactorial p=F*(p+b).choose p := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose,add_comm b p]
  have hl : b.ascFactorial p=F*(p+b-1).choose p := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose',add_comm b p]
  have hmob : p*(b+1).ascFactorial (p-1)=F*(p+b-1).choose (p-1) := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose,← mul_assoc,
      show b+(p-1)=p+b-1 by omega]
    have ef : p.factorial=p*(p-1).factorial := by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ p)] using Nat.factorial_succ (p-1)
    rw [← ef]
  obtain ⟨h₁,h₂⟩ := hh
  rw [hm,hmob] at h₁
  rw [hl] at h₂
  change _+F*(b*(2*p*b*(c*U+U))) ≤ _ at h₁
  change F*(p*b*(w*b)^(p-1)+G*(p*(p*U*(3*(p*b+1))+U*(c*U+U))+
    ((p-1)*b)^2*((p-1)*b))) ≤ G*p*(F*_) at h₂
  constructor
  · have e : (p+b).choose p + b*(2*p*b*(c*U+U)) ≤ b*((p+b-1).choose (p-1)) := by
      apply (Nat.mul_le_mul_left_iff hf).mp
      linarith only [h₁]
    apply le_trans _ e
    unfold U
    gcongr
  · have e : p*(b*s+p*U*(3*(p*b+1))+U*(c*U+U))+((p-1)*b)^2*((p-1)*b) ≤
        p*((p+b-1).choose p) := by
      apply (Nat.mul_le_mul_left_iff (Nat.mul_pos hf he)).mp
      linarith only [h₂,Nat.mul_le_mul_left (F*p*b) es]
    apply le_trans _ e
    unfold U at *
    gcongr

end TR31.Large

module
public import TR31.ChainNumbers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Endpoint bounds without division

Use the same multiplier F for all three binomial coefficients, to allow
coefficientwise checks of the resulting univariate polynomials.
-/
@[expose] public section
namespace TR31.Large

set_option maxHeartbeats 3800000

def Envelope (p q F P L R g : ℕ) : Prop :=
  let N := p+q
  let d := p*q+1
  let a := p-1
  let c := (q-1)*a
  let Z := (P+F*d)*p+F*2*N*d
  F*(((3*p+1)^2*N*N+3*N)*d + p*d) ≤ P*p ∧
  F*(4*d*N*d+q*d) ≤ P*q ∧
  (Z+F*(3*p*c+d)*N*d)*a+F*p^2*N*d ≤ L*N*d ∧
  (L+F*(2*p^2+4*d))*N*d + F*d*q ≤ P*q ∧
  Z*(c+1)+F*c^2*N*d ≤ R*N*d ∧
  (P+F*d)*g ≤ F*N^(p-1)*d

theorem Envelope.apply {p q F P L R g s : ℕ}
    (hn : 0 < p+q) (hf : 0 < F)
    (hP : F*(p+q).choose p=P)
    (hL : F*(q+(p-1)-1).choose q=L)
    (hR : F*(q+(p-1)-1).choose (q-1)=R)
    (h : Envelope p q F P L R g)
    (lo : s*(p*q+1) ≤ (p+q).choose p + (p*q+1))
    (hi : (p+q).choose p ≤ s*(p*q+1) + (p*q+1))
    (sw : s*g ≤ (p+q)^(p-1) → ∃ T, Sweep p q s T) :
    Bounds p q s := by
  let N := p+q
  let d := p*q+1
  let a := p-1
  let c := (q-1)*a
  let Z := (P+F*d)*p+F*2*N*d
  have hd : 0 < d := Nat.succ_pos _
  have ff := Nat.mul_pos hf hd
  have ffn := Nat.mul_pos ff hn
  have h₁ : P ≤ F*s*d+F*d := by
    change _ ≤ s*d+d at hi
    linarith only [hP,Nat.mul_le_mul_left F hi]
  have h₂ : F*s*d ≤ P+F*d := by
    change s*d ≤ _+d at lo
    linarith only [hP,Nat.mul_le_mul_left F lo]
  obtain ⟨g₁,g₂,g₃,g₄,g₅,g₆⟩ := h
  refine ⟨?_,?_,?_,sw ?_⟩
  · apply (Nat.mul_le_mul_left_iff ff).mp
    change F*(((3*p+1)^2*N*N+3*N)*d + p*d) ≤ P*p at g₁
    change _*((3*p+1)^2*N*N+3*N) ≤ _
    linarith only [g₁,Nat.mul_le_mul_right p h₁]
  · apply (Nat.mul_le_mul_left_iff ff).mp
    change F*(4*d*N*d+q*d) ≤ P*q at g₂
    change _*(4*d*N) ≤ _
    linarith only [g₂,Nat.mul_le_mul_right q h₁]
  · intro A B eA eB
    change s*q ≤ A*N+4*d*N at eA
    change B*N ≤ s*p+2*N at eB
    change F*(q+a-1).choose q=L at hL
    change F*(q+a-1).choose (q-1)=R at hR
    change 0 < F*d*N at ffn
    have z : F*d*N*B ≤ Z := by
      unfold Z
      linarith only [Nat.mul_le_mul_left (F*d) eB,Nat.mul_le_mul_right p h₂]
    refine ⟨?_,?_,?_⟩
    · apply (Nat.mul_le_mul_left_iff ffn).mp
      change (Z+F*(3*p*c+d)*N*d)*a+F*p^2*N*d ≤ L*N*d at g₃
      change _*((B+3*p*c+d)*a+p^2) ≤ _*(q+a-1).choose q
      linarith only [g₃,Nat.mul_le_mul_right a z,congrArg (· * (N*d)) hL]
    · apply (Nat.mul_le_mul_left_iff ffn).mp
      change (L+F*(2*p^2+4*d))*N*d + F*d*q ≤ P*q at g₄
      change _*((q+a-1).choose q+2*p^2) ≤ _
      linarith only [g₄,Nat.mul_le_mul_right q h₁,Nat.mul_le_mul_left (F*d) eA,
        congrArg (· * (N*d)) hL]
    · apply (Nat.mul_le_mul_left_iff ffn).mp
      change Z*(c+1)+F*c^2*N*d ≤ R*N*d at g₅
      change _*(B*(c+1)+c^2) ≤ _*(q+a-1).choose (q-1)
      linarith only [g₅,Nat.mul_le_mul_right (c+1) z,congrArg (· * (N*d)) hR]
  · apply (Nat.mul_le_mul_left_iff ff).mp
    change (P+F*d)*g ≤ F*(p+q)^(p-1)*d at g₆
    linarith only [g₆,Nat.mul_le_mul_right g h₂]

theorem row_products (p q : ℕ) (hp : 2 ≤ p) (hq : 1 ≤ q) :
    p.factorial*(p+q).choose p=(q+1).ascFactorial p ∧
    p.factorial*(q+(p-1)-1).choose q=p*(p-1)*(q+1).ascFactorial (p-2) ∧
    p.factorial*(q+(p-1)-1).choose (q-1)=p*q.ascFactorial (p-1) := by
  refine ⟨?_,?_,?_⟩
  · rw [add_comm p q,Nat.ascFactorial_eq_factorial_mul_choose]
  · rw [Nat.ascFactorial_eq_factorial_mul_choose,
      show q+(p-1)-1=q+(p-2) by omega,Nat.choose_symm_of_eq_add (show q+(p-2)=q+(p-2) by rfl)]
    have ef : p.factorial=p*(p-1)*(p-2).factorial := by
      obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hp
      rw [show 2+x-1=x+1 by omega,show 2+x-2=x by omega,show 2+x=x+1+1 by omega,
        Nat.factorial_succ,Nat.factorial_succ,mul_assoc]
    rw [ef,mul_assoc]
  · rw [Nat.ascFactorial_eq_factorial_mul_choose',
      Nat.choose_symm_of_eq_add (show q+(p-1)-1=(q-1)+(p-1) by omega)]
    have ef : p.factorial=p*(p-1).factorial := by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ p)] using Nat.factorial_succ (p-1)
    rw [ef,mul_assoc]

end TR31.Large

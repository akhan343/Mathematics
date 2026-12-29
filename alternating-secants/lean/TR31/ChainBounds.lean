module
public import TR31.ChainRows
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Two polynomial envelopes for fixed exterior degree. -/
@[expose] public section
namespace TR31.Large
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

theorem rows4 (b : ℕ) (hb : 2730 ≤ b) : RowEnvelope 4 b 20 96 2 3 := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hb
  simp only [RowEnvelope, Nat.reduceSub, Nat.factorial_succ, Nat.factorial_zero,
    Nat.ascFactorial_succ, Nat.ascFactorial_zero]
  constructor <;> ring_nf <;> omega

theorem bounds4 {q s : ℕ} (hq : 4092 ≤ q)
    (lo : s*(4*q+1) ≤ (4+q).choose 4 + (4*q+1))
    (hi : (4+q).choose 4 ≤ s*(4*q+1) + (4*q+1)) : Bounds 4 q s := by
  obtain ⟨hP,hL,hR⟩ := row_products 4 q (by decide) (by omega)
  apply Envelope.apply (g:=96) (by omega) (Nat.factorial_pos _) hP hL hR _ lo hi
  · intro hs
    refine ⟨20*(4+q),by omega,by norm_num; omega,?_⟩
    intro b hb hn
    by_cases e : 2*(4+q) ≤ 3*b
    · right
      have h : 2730 ≤ b := by omega
      exact ⟨by omega,(rows4 b h).apply (by omega) (by decide) (by decide) (by omega) e hs⟩
    · left
      have h₁ : 3*b ≤ 2*(4+q) := by omega

      have h₃ : 3*(q-1-b)+15 ≥ 1*(4+q) := by omega
      have h₄ : 20*(4+q) - 4 + 4 = 20*(4+q) := by omega
      have h₅ : 48*(4+q)^2+6*(4+q)+912*(4+q) ≤
          60*(4+q)^2 := by
        obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hq
        ring_nf
        omega
      linarith only [Nat.pow_le_pow_left h₁ 2,h₁,h₅,
        Nat.mul_le_mul_right (20*(4+q)-4) h₃,
        congrArg (fun a => a*(4+q)) h₄,h₄,Nat.zero_le (4:ℕ)]
  · clear lo hi hP hL hR
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hq
    simp only [Envelope, Nat.reduceSub, Nat.factorial_succ, Nat.factorial_zero,
      Nat.ascFactorial_succ, Nat.ascFactorial_zero,show 4092+x-1=4091+x by omega]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring_nf <;> omega

theorem rows5 (b : ℕ) (hb : 192 ≤ b) : RowEnvelope 5 b 40 600 3 4 := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hb
  simp only [RowEnvelope, Nat.reduceSub, Nat.factorial_succ, Nat.factorial_zero,
    Nat.ascFactorial_succ, Nat.ascFactorial_zero]
  constructor <;> ring_nf <;> omega

theorem bounds5 {q s : ℕ} (hq : 251 ≤ q)
    (lo : s*(5*q+1) ≤ (5+q).choose 5 + (5*q+1))
    (hi : (5+q).choose 5 ≤ s*(5*q+1) + (5*q+1)) : Bounds 5 q s := by
  obtain ⟨hP,hL,hR⟩ := row_products 5 q (by decide) (by omega)
  apply Envelope.apply (g:=600) (by omega) (Nat.factorial_pos _) hP hL hR _ lo hi
  · intro hs
    refine ⟨40*(5+q),by omega,by norm_num; omega,?_⟩
    intro b hb hn
    by_cases e : 3*(5+q) ≤ 4*b
    · right
      have h : 192 ≤ b := by omega
      exact ⟨by omega,(rows5 b h).apply (by omega) (by decide) (by decide) (by omega) e hs⟩
    · left
      have h₁ : 4*b ≤ 3*(5+q) := by omega

      have h₃ : 4*(q-1-b)+24 ≥ 1*(5+q) := by omega
      have h₄ : 40*(5+q) - 5 + 5 = 40*(5+q) := by omega
      have h₅ : 135*(5+q)^2+12*(5+q)+3860*(5+q) ≤
          160*(5+q)^2 := by
        obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hq
        ring_nf
        omega
      linarith only [Nat.pow_le_pow_left h₁ 2,h₁,h₅,
        Nat.mul_le_mul_right (40*(5+q)-5) h₃,
        congrArg (fun a => a*(5+q)) h₄,h₄,Nat.zero_le (5:ℕ)]
  · clear lo hi hP hL hR
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hq
    simp only [Envelope, Nat.reduceSub, Nat.factorial_succ, Nat.factorial_zero,
      Nat.ascFactorial_succ, Nat.ascFactorial_zero,show 251+x-1=250+x by omega]
    refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring_nf <;> omega

end TR31.Large

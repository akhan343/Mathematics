module
public import TR31.LargeFirst
import Mathlib.Tactic.IntervalCases

/-! Uniform monotonicity and the explicit terminal row for each degree. -/
@[expose] public section
namespace TR31.Large

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def Ratio (p q : ℕ) := 41*(p+q)*(p*q+1)^3 ≤ p*((p+q).choose p)

def cutoff : ℕ → ℕ
  | 6 => 1030
  | 7 => 217
  | 8 => 103
  | 9 => 68
  | 10 => 53
  | 11 => 45
  | 12 => 40
  | 13 => 38
  | 14 => 36
  | 15 => 35
  | 16 => 34
  | p => p+p

private theorem cubic_cost (p q : ℕ) (hp : 6 ≤ p) (hq : 6 ≤ q) :
    (q+1)*(p*(q+1)+1)^3 ≤ (p+q)*(p*q+1)^3 := by
  have e : (q+1)^4 ≤ (p+q)*q^3 := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hp
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hq
    ring_nf
    omega
  have f : q*(p*(q+1)+1) ≤ (q+1)*(p*q+1) := by nlinarith
  apply (Nat.mul_le_mul_left_iff (show 0 < q^3 by positivity)).mp
  linarith only [Nat.mul_le_mul_left (q+1) (Nat.pow_le_pow_left f 3),
    Nat.mul_le_mul_right ((p*q+1)^3) e]

theorem Ratio.step {p q : ℕ} (hp : 6 ≤ p) (hq : 6 ≤ q)
    (h : Ratio p q) : Ratio p (q+1) := by
  have e := Nat.choose_mul_succ_eq (p+q) p
  rw [show p+q+1-p=q+1 by omega] at e
  unfold Ratio at *
  rw [← add_assoc]
  apply (Nat.mul_le_mul_right_iff (show 0 < q+1 by omega)).mp
  linarith only [Nat.mul_le_mul_left (41*(p+q+1)) (cubic_cost p q hp hq),
    Nat.mul_le_mul_right (p+q+1) h,congrArg (fun z => p*z) e]

theorem Ratio.mono {p q r : ℕ} (hp : 6 ≤ p) (hq : 6 ≤ q)
    (h : Ratio p q) (hr : q ≤ r) : Ratio p r := by
  induction r, hr using Nat.le_induction with
  | base => exact h
  | succ r hr ih => exact ih.step hp (by omega)

theorem Ratio.diagonal {p : ℕ} (hp : 6 ≤ p) (h : Ratio p p) : Ratio (p+1) (p+1) := by
  have e : ((p+1)*(p+1)+1)^3 ≤ 3*(p*p+1)^3 := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hp
    ring_nf
    omega
  have f : 3*(p+p).choose p ≤ (p+1+(p+1)).choose (p+1) := by
    have e₁ := Nat.choose_mul_succ_eq (p+p) p
    rw [show p+p+1-p=p+1 by omega] at e₁
    have e₂ := Nat.add_one_mul_choose_eq (p+p+1) p
    rw [show p+p+1+1=p+1+(p+1) by omega] at e₂
    apply (Nat.mul_le_mul_right_iff (show 0 < p+1 by omega)).mp
    linarith only [e₁,e₂,Nat.mul_le_mul_left ((p+p).choose p)
      (show 3*(p+1) ≤ 2*(p+p+1) by omega)]
  unfold Ratio at *
  have t : 82*(p*p+1)^3 ≤ (p+p).choose p := by
    apply (Nat.mul_le_mul_left_iff (show 0 < p by omega)).mp
    linarith only [h]
  linarith only [Nat.mul_le_mul_left (p+1) e,Nat.mul_le_mul_left (p+1) t,
    Nat.mul_le_mul_left (p+1) f]

theorem Ratio.from_seventeen {p q : ℕ} (hp : 17 ≤ p) (hpq : p ≤ q) : Ratio p q := by
  suffices h : Ratio p p from h.mono (by omega) (by omega) hpq
  clear hpq
  induction p, hp using Nat.le_induction with
  | base => unfold Ratio; decide +kernel
  | succ n hn ih => exact ih.diagonal (by omega)

theorem Ratio.of_cutoff {p q : ℕ} (hp : 6 ≤ p) (hpq : p ≤ q) (hn : cutoff p ≤ p+q) :
    Ratio p q := by
  by_cases hl : 17 ≤ p
  · exact from_seventeen hl hpq
  have hu : p ≤ 16 := by omega
  have h₀ : Ratio p (cutoff p-p) ∧ 6 ≤ cutoff p-p := by
    interval_cases p <;> unfold Ratio <;> decide +kernel
  exact h₀.1.mono hp h₀.2 (by omega)

theorem Ratio.first {p q s : ℕ} (hp : 6 ≤ p) (hpq : p ≤ q) (h : Ratio p q)
    (lo : s*(p*q+1) ≤ (p+q).choose p+(p*q+1))
    (hi : (p+q).choose p ≤ s*(p*q+1)+(p*q+1)) : Nonempty (First p q s) := by
  apply first_exists hp hpq _ lo hi
  let d := p*q+1
  have hz : 0 < d := by unfold d; omega
  have cost : p*d ≤ (p+q)*d^3 :=
    Nat.mul_le_mul (by omega) (by nlinarith [Nat.pow_le_pow_right hz (show 1 ≤ 3 by decide)])
  apply (Nat.mul_le_mul_right_iff hz).mp
  unfold Ratio at h
  unfold d at *
  linarith only [cost,h,Nat.mul_le_mul_left p hi]

theorem high_format (geo : ∀ {p q s : ℕ}, 6 ≤ p → 6 ≤ q → First p q s →
      min ((p+q).choose p) (s*(p*q+1)) ≤ secRank p (p+q) s)
    {p q : ℕ} (hp : 6 ≤ p) (hpq : p ≤ q) (h : Ratio p q) (s : ℕ) :
    secantDim p (p+q) s = expectedDim p (p+q) s := by
  rw [secantDim_eq_secRank]
  apply congrArg (fun n : ℕ => (n : WithBot ℕ∞))
  apply of_critical p (p+q) (by omega) (by omega)
  · rw [Nat.add_sub_cancel_left]
    let m := (p+q).choose p
    let d := p*q+1
    have hd : 0 < d := by unfold d; omega
    have lt : m < (m/d+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
    have e : criticalLow p (p+q) = m/d := by simp [criticalLow,m,d]
    rw [e]
    have he := Nat.div_mul_le_self m d
    rw [add_mul,one_mul] at lt
    obtain ⟨P⟩ := h.first (s:=m/d) hp hpq (by change _ ≤ m+d; unfold d at *; omega) lt.le
    exact (min_eq_right he).ge.trans (geo hp (by omega) P)
  · let m := (p+q).choose p
    let d := p*q+1
    have hd : 0 < d := by unfold d; omega
    let u := (m+p*q)/d
    have ht : m+p*q < (u+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
    rw [add_mul,one_mul] at ht
    have h₁ : u*d ≤ m+d := (Nat.div_mul_le_self _ d).trans (by unfold d; omega)
    have h₂ : m ≤ u*d := by unfold d at *; omega
    obtain ⟨P⟩ := h.first hp hpq h₁ (by change m ≤ u*d+d; omega)
    have e : criticalHigh p (p+q) = u := by simp [criticalHigh,m,d,u]
    rw [e]
    exact (min_eq_left h₂).ge.trans (geo hp (by omega) P)

end TR31.Large

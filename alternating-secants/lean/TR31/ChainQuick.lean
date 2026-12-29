module
public import TR31.LayerCheck
public import TR31.ChainPlan
import Mathlib.Tactic.Ring

/-! The same search with primitive arithmetic on naturals. -/
@[expose] public section
namespace TR31.Large.Quick
open Layered

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixl:70 " %ₙ " => Nat.mod

def rows (p b : ℕ) : ℕ :=
  bif p.beq 4 then b *ₙ (b +ₙ 1) *ₙ (b +ₙ 2) *ₙ (b +ₙ 3) /ₙ 24 else
  bif p.beq 3 then b *ₙ (b +ₙ 1) *ₙ (b +ₙ 2) /ₙ 6 else
  fast (p+b-1) p

lemma rows_eq (p b : ℕ) : rows p b = (p+b-1).choose p := by
  unfold rows
  cases e₄ : p.beq 4
  · cases e₃ : p.beq 3
    · exact fast_eq _ _
    · have : p=3 := Nat.eq_of_beq_eq_true e₃
      subst p
      rw [add_comm,Nat.choose_eq_asc_factorial_div_factorial']
      change b*(b+1)*(b+2)/6=_
      simp only [Nat.ascFactorial_succ,Nat.ascFactorial_zero]
      congr 1
      · ring
  · have : p=4 := Nat.eq_of_beq_eq_true e₄
    subst p
    rw [add_comm,Nat.choose_eq_asc_factorial_div_factorial']
    change b*(b+1)*(b+2)*(b+3)/24=_
    simp only [Nat.ascFactorial_succ,Nat.ascFactorial_zero]
    congr 1
    · ring

def last (p h b A B : ℕ) : Bool :=
  let m := rows p (b +ₙ 1)
  let d := p *ₙ b +ₙ 1
  let H := 3 *ₙ d -ₙ 1
  let r := 3 *ₙ p *ₙ b +ₙ 1
  (Nat.ble 4 b && (Nat.ble (A *ₙ d +ₙ h *ₙ H +ₙ r *ₙ r) m &&
    Nat.ble (A *ₙ d +ₙ B *ₙ (b +ₙ 1) +ₙ h *ₙ H +ₙ b *ₙ r) m))

def next (p h b A B y w t : ℕ) : Bool :=
  let x := A -ₙ y
  let z := B -ₙ (w +ₙ 2 *ₙ t)
  let u := p -ₙ 1
  let m := rows u (b +ₙ 1)
  let d := p *ₙ (b -ₙ 1) +ₙ 1
  let R := y *ₙ (u *ₙ b +ₙ 1) +ₙ w *ₙ (b +ₙ 1) +ₙ t *ₙ (2 *ₙ b +ₙ 1) +ₙ h *ₙ (3 *ₙ p)
  Nat.ble 5 b && (Nat.ble y A && (Nat.ble (w +ₙ 2 *ₙ t) B &&
    (Nat.ble (x *ₙ d +ₙ (z +ₙ y) *ₙ b +ₙ h *ₙ (3 *ₙ d -ₙ 1) +ₙ t) (rows p b) &&
    (Nat.ble (R +ₙ (u *ₙ b) *ₙ (u *ₙ b)) m &&
    (Nat.ble (R +ₙ x *ₙ p +ₙ u *ₙ u *ₙ b) m &&
    Nat.ble (R +ₙ x *ₙ p +ₙ z) m)))))

def pick (p h b A B : ℕ) : ℕ × ℕ × ℕ :=
  let j := p -ₙ 1
  let r := rows j (b +ₙ 1) -ₙ (p *ₙ (A +ₙ 3 *ₙ h) +ₙ B)
  let y₀ := r /ₙ (j *ₙ (b -ₙ 1))
  let Z := j *ₙ j *ₙ b
  let H := j *ₙ b *ₙ (j *ₙ b) -ₙ p *ₙ (A -ₙ y₀)
  let z₀ := bif Nat.ble Z H then H else Z
  let lim := (B +ₙ y₀ -ₙ 9 *ₙ p *ₙ p *ₙ (b -ₙ 1)) *ₙ j /ₙ (2 *ₙ p)
  let T := bif Nat.ble lim (b +ₙ 2) then b +ₙ 2 else lim
  let D := r /ₙ (2 *ₙ b -ₙ 1) -ₙ 1
  let F := (B -ₙ z₀) /ₙ 2
  let J := bif Nat.ble T D then T else D
  let target := bif Nat.ble F J then F else J
  let u := (r -ₙ target +ₙ b -ₙ 2) /ₙ (b -ₙ 1)
  let l := r -ₙ u *ₙ (b -ₙ 1)
  let w := (j -ₙ (u -ₙ 2 *ₙ l) %ₙ j) %ₙ j
  ((u +ₙ w -ₙ 2 *ₙ l) /ₙ j,w,l -ₙ w)

def run (p h : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | b+1,A,B =>
      last p h (b+1) A B ||
      let (y,w,t) := pick p h (b+1) A B
      next p h (b+1) A B y w t && run p h b (A -ₙ y) (B -ₙ (w +ₙ 2 *ₙ t) +ₙ y)

theorem run_ok {p h b A B : ℕ} (hp : 4 ≤ p) (hr : run p h b A B) : Chain p h b A B := by
  induction b generalizing A B with
  | zero => simp [run] at hr
  | succ b ih =>
    rw [run,Bool.or_eq_true] at hr
    rcases hr with hl|hr
    · simp only [last,rows_eq,Bool.and_eq_true,Nat.ble_eq] at hl
      obtain ⟨g₁,g₂,g₃⟩ := hl
      rw [show p+(b+1 +ₙ 1)-1=p+(b+1) by change p+(b+1+1)-1=p+(b+1); omega] at g₂ g₃
      apply Chain.stop g₁
      · rw [pow_two]
        exact g₂
      · exact g₃
    · obtain ⟨y,w,t,e⟩ : ∃ y w t, pick p h (b+1) A B=(y,w,t) :=
        by obtain ⟨y,w,t⟩ := pick p h (b+1) A B; exact ⟨y,w,t,rfl⟩
      rw [e] at hr
      simp only [Bool.and_eq_true,next,rows_eq,Nat.ble_eq] at hr
      obtain ⟨⟨g₁,g₂,g₃,g₄,g₅,g₆,g₇⟩,tail⟩ := hr
      rw [show p -ₙ 1 + (b+1 +ₙ 1) - 1=p+(b+1)-1 by change p-1+(b+1+1)-1=p+(b+1)-1; omega] at g₅ g₆ g₇
      change w+2*t ≤ B at g₃
      let x := A-y
      let z := B-(w+2*t)
      have eq : right p (b+1) x y w t h (3*p) = grouped p (b+1) y w t h+x*p := by
        unfold right grouped
        omega
      refine .step (x:=x) (y:=y) (z:=z) (w:=w) (t:=t) g₁
        (by unfold x; omega) (by unfold z; omega) ?_ ?_ ?_ ?_ (ih tail)
      · unfold cost wt
        rw [Nat.sub_add_cancel (by omega)]
        exact g₄
      · rw [pow_two]
        exact g₅
      · rw [eq,pow_two]
        exact g₆
      · rw [eq]
        exact g₇

def verify (p q s A B h z w t : ℕ) : Bool :=
  let m := fast (q+(p-1)-1) q
  let n := fast (q+(p-1)-1) (q-1)
  let l := fast (q+(p-1)) q
  let r := right q (p-1) 0 B w t h (3*p+1)
  let y := wt q (p-1) B A h (3*p+1)
  decide (A+B+3*h=s ∧ z+w+2*t=A ∧ (z+B)*(p-1)+(p-2)^2 ≤ m ∧
    B*((q-1)*(p-1)+1)+((q-1)*(p-1))^2 ≤ n ∧
    r+3*p*((q-1)*(p-1)) ≤ n ∧
    min l y ≤ min m ((z+B)*(p-1)+t)+min n (r+z) ∧
    min (fast (p+q) p) (s*(p*q+1)) ≤ cost p (q-1) A B h + min l y) &&
  run p h (q-1) A B

def test (p q s : ℕ) : Bool :=
  let r := s*(p*q+1-p)-fast (p+q-1) p
  let L := (p-1)*(q-1)
  let B := r/L
  let h := r%L
  let A := s-(B+3*h)
  let Y := fast (p+q-2) (p-2)-(p-2)^2
  let z := Y/(p-1)-B
  let t := Y%(p-1)+(p-2)^2
  verify p q s A B h z (A-(z+2*t)) t

theorem verify_ok {p q s A B h z w t : ℕ} (hp : 4 ≤ p) (hv : verify p q s A B h z w t) :
    Nonempty (ChainPlan p q s) := by
  simp only [verify,fast_eq,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨g₁,g₂,g₃,g₄,g₅,g₆,g₇⟩,e⟩ := hv
  exact ⟨⟨A,B,h,g₁,run_ok hp e,⟨z,w,t,g₂,g₃,g₄,g₅,g₆⟩,g₇⟩⟩

theorem test_ok {p q s : ℕ} (hp : 4 ≤ p) (ht : test p q s) :
    Nonempty (ChainPlan p q s) := by
  unfold test at ht
  exact verify_ok hp ht

def both (p N : ℕ) : Bool :=
  let q := N-p
  let m := fast N p
  test p q (m/(p*q+1)) && test p q ((m+p*q)/(p*q+1))

end TR31.Large.Quick

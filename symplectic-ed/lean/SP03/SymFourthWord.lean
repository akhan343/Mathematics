module
public import SP03.SymFourthDot
public import SP03.SymCubicWord

/-! The middle coefficient is itself a vector in base 2^28.
There is one component for each desired pure power. At most ten
factorizations contribute to a monomial of degree at most five. -/
@[expose] public section
namespace SP03.SymFourth.Fast
open SymHidden SymWord
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

theorem digit_sum {n B : ℕ} (f : Fin n → ℕ)
    (h : ∀ i j, j < 96 → digit (f i) j ≤ B) (b : n*B < base) :
    ∀ j < 96, digit (∑ i, f i) j = ∑ i, digit (f i) j ∧ digit (∑ i, f i) j ≤ n*B := by
  induction n with
  | zero => simp [digit]
  | succ n ih =>
    rw [Nat.succ_mul] at b ⊢
    have a := ih (fun i => f i.castSucc) (fun i => h _) (by omega)
    have c : n*B+1*B < base := by simpa using b
    intro j hj
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc (f:=fun i => digit (f i) j)]
    have z := digit_add_mul (fun i hi => (a i hi).2) (h (Fin.last n)) c j hj
    rw [one_mul,one_mul] at z
    rw [z]
    exact ⟨congrArg (· + _) (a j hj).1, Nat.add_le_add (a j hj).2 (h _ j hj)⟩

private theorem digit_mul {c y : ℕ} (hc : c ≤ 1024) (hy : valid y = true)
    (j : ℕ) (hj : j < 96) :
    digit (c*y) j = c * digit y j ∧ digit (c*y) j ≤ 1024*1024 := by
  have e := digit_add_mul (x:=0) (a:=0) (c:=c) (fun i _ => by simp [digit])
    (fun i hi => (valid_ok hy i hi).le) (by unfold base; omega) j hj
  have d : digit (c*y) j = c * digit y j := by simpa [digit] using e
  exact ⟨d,d.le.trans (Nat.mul_le_mul hc (valid_ok hy j hj).le)⟩

def limit := 18*(1024*1024)

theorem dot_digit (u x y : ℕ) (h : Good u y) (j : ℕ) (hj : j < 96) :
    digit (dot u (spread u x 18) y) j =
      ∑ r : Root, read x r.val * digit (chunk u (17-r.val) y) j ∧
    digit (dot u (spread u x 18) y) j ≤ limit := by
  let f (r : Root) := read x r.val * chunk u (17-r.val) y
  have e (r : Root) := digit_mul (c:=read x r.val)
    (Nat.mod_lt _ (by decide : 0<1024)).le (h (17-r.val) (by omega)).1
  rw [dot_eq _ _ _ h]
  obtain ⟨s,z⟩ := digit_sum f (fun r j hj => (e r j hj).2) (by decide) j hj
  exact ⟨s.trans (Finset.sum_congr rfl (fun r _ => (e r j hj).1)),z⟩

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

theorem total_eq (f : ℕ → ℕ) (n : ℕ) :
    total f n = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Fin.sum_univ_castSucc]; rfl

def residue (u target v : ℕ) :=
  let w := if target < u then 1 <<< (28*target) else 0
  reduce v w ((v-w)/1009)

theorem residue_ok {f : ℕ → ℕ} {n u target : ℕ}
    (h : residue u target (total f n) = true) (nle : n ≤ 10)
    (hb : ∀ i : Fin n, ∀ j < 96, digit (f i.val) j ≤ limit)
    (j : ℕ) (hj : j < u) (h96 : j < 96) :
    ∑ i : Fin n, (digit (f i.val) j : F) = if target = j then 1 else 0 := by
  have h1 := reduce_ok h j h96
  rw [total_eq,(digit_sum (fun i : Fin n => f i.val) hb
    (by unfold limit base; omega) j h96).1,Nat.cast_sum] at h1
  refine h1.trans ?_
  split
  · simp [SymCubic.digit_pow]
  · simp [digit,show target ≠ j by omega]

#print axioms dot_digit
#print axioms residue_ok
end SP03.SymFourth.Fast
end

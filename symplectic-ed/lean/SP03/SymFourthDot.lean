module
public import SP03.SymWord
public import SP03.SymFourthBasis

/-! Simultaneous dot products by extraction of the middle coefficient
of an integer product. The low-order tail is bounded explicitly, so
there is no carry into that coefficient. The 18 terms correspond to
the pivots of a single character. -/
@[expose] public section
namespace SP03.SymFourth.Fast
open SymHidden
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def radix (u : ℕ) := 2 ^ (28*u)

def chunk (u i x : ℕ) := (x >>> (28*u*i)) % radix u

def spread (u x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => spread u x n + (SymHidden.read x n <<< (28*u*n))

def dot (u a y : ℕ) := chunk u 17 (a*y)

def maskTest (u M : ℕ) :=
  all 18 fun i => SymWord.valid (chunk u i M) &&
    decide (65536*(chunk u i M+1) ≤ radix u)

def Good (u y : ℕ) : Prop :=
  ∀ i < 18, SymWord.valid (chunk u i y) = true ∧ 65536*(chunk u i y+1) ≤ radix u

theorem good {u M y : ℕ} (test : maskTest u M = true) (ok : (y &&& M) = y) :
    Good u y := by
  intro i hi
  obtain ⟨v,e⟩ := Bool.and_eq_true_iff.mp (each test i hi)
  have h : (chunk u i y &&& chunk u i M) = chunk u i y := by
    rw [chunk,chunk,radix,← Nat.and_mod_two_pow,← Nat.shiftRight_and_distrib,ok]
  refine ⟨?_,(Nat.mul_le_mul_left 65536 (Nat.add_le_add_right
    (show chunk u i y ≤ chunk u i M by rw [← h]; exact Nat.and_le_right) 1)).trans
    (of_decide_eq_true e)⟩
  have b := beq_iff_eq.mp v
  apply beq_iff_eq.mpr
  calc
    _ = chunk u i y &&& chunk u i M &&& SymWord.rep 1023 := by rw [h]
    _ = _ := by rw [Nat.and_assoc,b,h]

theorem chunk_eq (u i x : ℕ) : chunk u i x = x / (radix u)^i % radix u := by
  rw [chunk,Nat.shiftRight_eq_div_pow,radix,pow_mul]

theorem spread_eq (u x n : ℕ) :
    spread u x n = ∑ i : Fin n, SymHidden.read x i.val * (radix u)^i.val := by
  induction n with
  | zero => simp [spread]
  | succ n ih =>
    rw [spread,ih,Fin.sum_univ_castSucc,Nat.shiftLeft_eq,pow_mul]
    rfl

variable {u y : ℕ}

theorem radix_pos (u : ℕ) : 0 < radix u := pow_pos (by decide) _

theorem Good.low (h : Good u y) {n : ℕ} (hn : n ≤ 18) :
    65536 * (y % (radix u)^n) ≤ (radix u)^n := by
  cases n with
  | zero => simp [Nat.mod_one]
  | succ n =>
    have b := (h n hn).2
    rw [chunk_eq] at b
    rw [Nat.mod_pow_succ]
    have z := Nat.mod_lt y (pow_pos (radix_pos u) n)
    calc
      _ ≤ 65536 * ((radix u)^n + (radix u)^n * (y / (radix u)^n % radix u)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right z.le _)
      _ = (radix u)^n * (65536 * (y / (radix u)^n % radix u + 1)) := by ring
      _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_left _ b

private theorem small_sum (a : Root → ℕ) (b : ℕ) (hb : 0 < b)
    (ha : ∀ i, 65536 * a i ≤ 1024*b) : ∑ i, a i < b := by
  have h : 65536 * (∑ i, a i) ≤ ∑ _i : Root, 1024*b := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => ha i
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
  omega

/-- The reversed order stores pivot i in coefficient 17-i of y. -/
theorem dot_eq (u x y : ℕ) (h : Good u y) :
    dot u (spread u x 18) y =
      ∑ i : Root, SymHidden.read x i.val * chunk u (17-i.val) y := by
  let b := radix u
  let a (i : Root) := SymHidden.read x i.val
  let low (i : Root) := a i * b^i.val * (y % b^(17-i.val))
  let high (i : Root) := a i * (y / b^(17-i.val))
  let mid (i : Root) := a i * chunk u (17-i.val) y
  have bp : 0 < b := radix_pos _
  have hi (i : Root) : i.val ≤ 17 := by omega
  have ha (i : Root) : a i ≤ 1024 := (Nat.mod_lt _ (by decide : 0<1024)).le
  have lo : (∑ i, low i) < b^17 := by
    apply small_sum _ _ (pow_pos bp _)
    intro i
    have z : b^i.val * b^(17-i.val) = b^17 := by
      rw [← pow_add,Nat.add_sub_of_le (hi i)]
    calc
      _ = a i * (b^i.val * (65536 * (y % b^(17-i.val)))) := by dsimp [low]; ring
      _ ≤ 1024 * (b^i.val * b^(17-i.val)) :=
        Nat.mul_le_mul (ha i) (Nat.mul_le_mul_left _ (h.low (by omega)))
      _ = _ := by rw [z]
  have mi : (∑ i, mid i) < b := by
    apply small_sum _ _ bp
    intro i
    have a' := (h (17-i.val) (by omega)).2
    rw [Nat.mul_add,Nat.mul_one] at a'
    change 65536 * (a i * chunk u (17-i.val) y) ≤ _
    rw [mul_left_comm]
    exact Nat.mul_le_mul (ha i) ((Nat.le_add_right _ _).trans a')
  have f (i : Root) : a i * b^i.val * y = low i + b^17 * high i := by
    have z : b^i.val * b^(17-i.val) = b^17 := by
      rw [← pow_add,Nat.add_sub_of_le (hi i)]
    dsimp only [low,high]
    rw [← z]
    calc
      _ = a i * b^i.val * (y % b^(17-i.val) + b^(17-i.val) * (y / b^(17-i.val))) := by
        rw [Nat.mod_add_div]
      _ = _ := by ring
  have g (i : Root) : high i = mid i + b * (a i * ((y / b^(17-i.val)) / b)) := by
    dsimp only [high,mid]
    rw [chunk_eq]
    change a i * _ = a i * (_ % b) + b * (a i * _)
    rw [mul_left_comm b (a i),← mul_add,Nat.mod_add_div]
  have split : spread u x 18 * y = (∑ i, low i) + b^17 * ∑ i, high i := by
    rw [spread_eq,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => f i)
  have s : ∑ i, high i = (∑ i, mid i) + b * ∑ i, a i * ((y / b^(17-i.val)) / b) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => g i)
  rw [dot,chunk_eq,split,Nat.add_mul_div_left _ _ (pow_pos bp _),Nat.div_eq_of_lt lo,
    zero_add,s]
  change (_ + b * _) % b = _
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt mi]

#print axioms dot_eq
end SP03.SymFourth.Fast
end

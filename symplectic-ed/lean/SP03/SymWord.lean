module
public import SP03.SymHiddenRank

/-! Packed 96-component vectors, with 28 bits per component. The checks
below operate on entire words. Their soundness uses ordinary natural
number arithmetic and only needs bounds on the low 96 components. -/
@[expose] public section
namespace SP03.SymWord
open SymHidden

set_option maxHeartbeats 1000000

/-- A word with a one in each low digit. -/
def ones : ℕ := ((1 <<< 2688) - 1) / (base - 1)

/-- A constant vector encoded as one natural number. -/
def rep (c : ℕ) : ℕ := ones * c

set_option maxRecDepth 4096 in
private theorem ones_pack : ones = pack 96 (fun _ => 1) := by decide

private theorem pack_const (n c : ℕ) :
    pack n (fun _ => 1) * c = pack n (fun _ => c) := by
  induction n with
  | zero => simp [pack]
  | succ n ih => rw [pack,pack,add_mul,one_mul,mul_assoc,ih]

theorem digit_rep {c : ℕ} (hc : c < base) (j : ℕ) (hj : j < 96) :
    digit (rep c) j = c := by
  rw [rep,ones_pack,pack_const]
  generalize 96 = n at *
  induction j generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      change pack (n+1) (fun _ => c) % base = c
      rw [pack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [digit_next,pack,Nat.shiftRight_eq_div_pow,
        Nat.add_mul_div_left _ _ (by decide : 0 < base),Nat.div_eq_of_lt hc,zero_add]
      exact ih n (by omega)

theorem digit_mask {x c : ℕ} (hc : c < base) (h : (x &&& rep c) = x)
    (j : ℕ) (hj : j < 96) : digit x j ≤ c := by
  calc
    digit x j = digit (x &&& rep c) j := congrArg (fun w => digit w j) h.symm
    _ = digit x j &&& digit (rep c) j := by
      rw [digit,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]
      rfl
    _ ≤ digit (rep c) j := Nat.and_le_right
    _ = c := digit_rep hc j hj

private theorem split_word (x y c : ℕ) :
    x + c*y = (digit x 0 + c*digit y 0) + base * (x >>> 28 + c*(y >>> 28)) := by
  change x + c*y = (x%base + c*(y%base)) + base * (x >>> 28 + c*(y >>> 28))
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.mul_add base,
    add_add_add_comm, mul_left_comm base c, ← Nat.mul_add c,
    Nat.mod_add_div,Nat.mod_add_div]

/-- No condition on any digit beyond this word is needed. -/
theorem digit_add_mul_of_lt {x y c : ℕ}
    (h : ∀ i < 96, digit x i + c * digit y i < base) (j : ℕ) (hj : j < 96) :
    digit (x + c*y) j = digit x j + c*digit y j := by
  generalize 96 = n at *
  induction j generalizing x y n with
  | zero =>
    change (x + c*y) % base = _
    rw [split_word,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h 0 hj)]
  | succ j ih =>
    rw [digit_next,split_word,Nat.shiftRight_eq_div_pow,
      Nat.add_mul_div_left _ _ (by decide : 0 < base),Nat.div_eq_of_lt (h 0 (by omega)),
      zero_add,digit_next,digit_next]
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
    apply ih (n:=n-1) _ (by omega)
    intro i hi
    have e := h (i+1) (by omega)
    rw [digit_next,digit_next,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow] at e
    exact e

/-- A single mask checks the 10-bit entry bound for the whole vector. -/
def valid (w : ℕ) := (w &&& rep 1023) == w

theorem valid_ok {w : ℕ} (h : valid w = true) (j : ℕ) (hj : j < 96) :
    digit w j < 1024 :=
  Nat.lt_succ_of_le (digit_mask (by decide : 1023 < base) (beq_iff_eq.mp h) j hj)

/-- An individual step of an accumulation with a bounded coefficient. -/
theorem digit_add_mul {x y c a b : ℕ}
    (hx : ∀ i < 96, digit x i ≤ a) (hy : ∀ i < 96, digit y i ≤ b)
    (h : a + c*b < base) (j : ℕ) (hj : j < 96) :
    digit (x + c*y) j = digit x j + c*digit y j :=
  digit_add_mul_of_lt (fun i hi =>
    (Nat.add_le_add (hx i hi) (Nat.mul_le_mul_left c (hy i hi))).trans_lt h) j hj

theorem digit_add_mul_le {x y c a b : ℕ}
    (hx : ∀ i < 96, digit x i ≤ a) (hy : ∀ i < 96, digit y i ≤ b)
    (h : a + c*b < base) (j : ℕ) (hj : j < 96) :
    digit (x + c*y) j ≤ a + c*b := by
  rw [digit_add_mul hx hy h j hj]
  exact Nat.add_le_add (hx j hj) (Nat.mul_le_mul_left c (hy j hj))

theorem cast_add_mul {x y c a b : ℕ}
    (hx : ∀ i < 96, digit x i ≤ a) (hy : ∀ i < 96, digit y i ≤ b)
    (h : a + c*b < base) (j : ℕ) (hj : j < 96) :
    (digit (x + c*y) j : F) = (digit x j : F) + (c : F) * digit y j := by
  rw [digit_add_mul hx hy h j hj,Nat.cast_add,Nat.cast_mul]

/-- If the per-component difference is strictly smaller in absolute value
than the base, equality of packed words forces equality of the components.
This works even if the summands carry on both sides. -/
private theorem balanced {x y z q n : ℕ}
    (e : x + 1009*z = y + 1009*q)
    (h : ∀ i < n, digit x i + 1009*digit z i < digit y i + 1009*digit q i + base ∧
      digit y i + 1009*digit q i < digit x i + 1009*digit z i + base)
    (j : ℕ) (hj : j < n) :
    digit x j + 1009*digit z j = digit y j + 1009*digit q j := by
  induction j generalizing x y z q n with
  | zero =>
    rw [split_word x z,split_word y q] at e
    specialize h 0 hj
    change _ + 268435456 * _ = _ + 268435456 * _ at e
    change _ < _ + 268435456 ∧ _ < _ + 268435456 at h
    omega
  | succ j ih =>
    rw [split_word x z,split_word y q] at e
    have h0 := h 0 (by omega)
    change _ + 268435456 * _ = _ + 268435456 * _ at e
    change _ < _ + 268435456 ∧ _ < _ + 268435456 at h0
    have e' : x >>> 28 + 1009*(z >>> 28) = y >>> 28 + 1009*(q >>> 28) := by omega
    simp only [digit_next]
    apply ih (n:=n-1) e' _ (by omega)
    intro i hi
    simpa only [digit_next] using h (i+1) (by omega)

private theorem cast_congr {x y z q : ℕ} (h : x + 1009*z = y + 1009*q) :
    (x : F) = (y : F) := by
  have z0 : (1009 : F) = 0 := by decide
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,z0,zero_mul,add_zero] using
    congrArg (fun n : ℕ => (n : F)) h

/-- Compare two accumulated vectors with a signed multiple of 1009 per
component. Each signed quotient is stored with bias 2^17. -/
def equalMod (x y q : ℕ) :=
  (q &&& rep 262143) == q && x + 1009 * rep 131072 == y + 1009 * q

theorem equalMod_ok {x y q : ℕ} (h : equalMod x y q = true)
    (hx : ∀ i < 96, digit x i ≤ 128*1024*1024)
    (hy : ∀ i < 96, digit y i ≤ 128*1024*1024)
    (j : ℕ) (hj : j < 96) : (digit x j : F) = (digit y j : F) := by
  simp only [equalMod,Bool.and_eq_true,beq_iff_eq] at h
  apply cast_congr (balanced (n:=96) h.2 _ j hj)
  intro i hi
  have hq := digit_mask (by decide : 262143 < base) h.1 i hi
  rw [digit_rep (by decide : 131072 < base) i hi]
  specialize hx i hi
  specialize hy i hi
  change _ < _ + 268435456 ∧ _ < _ + 268435456
  omega

/-- Check the ordinary quotient and a 10-bit representative of each residue. -/
def reduce (v w q : ℕ) : Bool :=
  valid w && (q &&& rep 262143) == q && v == w + 1009*q

theorem reduce_valid {v w q : ℕ} (h : reduce v w q = true) : valid w = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1

theorem reduce_ok {v w q : ℕ} (h : reduce v w q = true) (j : ℕ) (hj : j < 96) :
    (digit v j : F) = (digit w j : F) := by
  simp only [reduce,Bool.and_eq_true,beq_iff_eq] at h
  have hw : ∀ i < 96, digit w i ≤ 1023 := fun i hi => Nat.le_of_lt_succ (valid_ok h.1.1 i hi)
  have hq := digit_mask (by decide : 262143 < base) h.1.2
  rw [h.2,cast_add_mul hw hq (by decide) j hj]
  rw [Nat.cast_ofNat,show (1009 : F) = 0 by decide,zero_mul,add_zero]

#print axioms reduce_ok
#print axioms equalMod_ok
end SP03.SymWord

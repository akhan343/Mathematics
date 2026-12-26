module
public import SP03.SymWord
public import SP03.SymBoundaryProduct

/-! The sparse linear combination used for both cubic lookups and
commutations. Each entry in a list contains a ten-bit residue and a
ten-bit quadratic index. The accumulator holds 96 coordinates. -/
@[expose] public section
namespace SP03.SymCubic
open SymHidden SymWord
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

def combo : ℕ → ℕ → (ℕ → ℕ) → ℕ
  | 0, _, _ => 0
  | n+1, w, z => if w = 0 then 0 else
      combo n (w >>> 20) z + w%1024 * z (w/1024%1024%400)

def Good (z : ℕ → ℕ) : Prop := ∀ i < 400, valid (z i) = true

theorem head_le {z : ℕ → ℕ} (h : Good z) (w : ℕ) (j : ℕ) (hj : j < 96) :
    digit (z (w/1024%1024%400)) j ≤ 1024 :=
  (valid_ok (h _ (Nat.mod_lt _ (by decide))) _ hj).le

theorem step_le {n : ℕ} (w : ℕ) :
    n*(1024*1024) + w%1024*1024 ≤ (n+1)*(1024*1024) := by omega

theorem combo_le {z : ℕ → ℕ} (h : Good z) {n : ℕ} (hn : n ≤ 96) (w : ℕ) :
    ∀ j < 96, digit (combo n w z) j ≤ n*(1024*1024) := by
  induction n generalizing w with
  | zero => simp [combo,digit]
  | succ n ih =>
    intro j hj
    rw [combo]
    split
    · simp [digit]
    have b := step_le (n:=n) w
    exact (digit_add_mul_le (ih (by omega) _) (head_le h w)
      (by unfold base; omega) j hj).trans b

def unitVec (i : ℕ) : ℕ := if i < 96 then 1 <<< (28*i) else 0

theorem digit_pow (i j : ℕ) :
    digit (1 <<< (28*i)) j = if i = j then 1 else 0 := by
  induction j generalizing i with
  | zero =>
    cases i with
    | zero => rfl
    | succ i =>
      change (1 <<< (28*(i+1))) % base = 0
      rw [Nat.shiftLeft_eq,mul_add,mul_one,pow_add,one_mul,Nat.mul_mod_left]
  | succ j ih =>
    cases i with
    | zero => simp [digit,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt
        (show 1 < 2^(28*(j+1)) from Nat.one_lt_two_pow (by omega))]
    | succ i =>
      rw [digit_next,show 28*(i+1) = 28*i+28 by omega,Nat.shiftLeft_add,
        Nat.shiftLeft_shiftRight,ih]
      simp

theorem unit_ok (i j : ℕ) (hj : j < 96) :
    (digit (unitVec i) j : F) = if i = j then 1 else 0 := by
  rw [unitVec]
  split
  · simp [digit_pow]
  · simp [digit,show i ≠ j by omega]

def widen (w : ℕ) := pack 96 (read w)

theorem widen_at (w j : ℕ) (hj : j < 96) : digit (widen w) j = read w j :=
  SymBoundary.digit_pack (fun i _ => by unfold SymHidden.read base; omega) hj

theorem widen_le (w : ℕ) (j : ℕ) (hj : j < 96) : digit (widen w) j ≤ 1024 := by
  rw [widen_at w j hj]
  exact (Nat.mod_lt _ (by decide : 0<1024)).le

/-- Witnesses are computed by a single integer division. The mask and
the exact equality in the predicate verify them digit by digit. -/
def sameVec (v w : ℕ) : Bool := reduce v w ((v-w)/1009)

def difference (v w r : ℕ) : Bool :=
  let y := w + 1*widen r
  equalMod v y ((v + 1009 * rep 131072 - y)/1009)

theorem diff_ok {a b : ℕ → ℕ} (ha : Good a) (hb : Good b) {x y r : ℕ}
    (eq : difference (combo 96 x a) (combo 96 y b) r = true)
    (j : ℕ) (hj : j < 96) :
    (digit (combo 96 x a) j : F) - (digit (combo 96 y b) j : F) = (read r j : F) := by
  have h := combo_le hb (n:=96) le_rfl y
  have h' := digit_add_mul_le (c:=1) h (widen_le r) (by decide)
  have t := equalMod_ok eq (fun i e => (combo_le ha (n:=96) le_rfl x i e).trans (by decide))
    (fun i e => (h' i e).trans (by decide)) j hj
  rw [cast_add_mul h (widen_le r) (by decide) j hj,widen_at r j hj,
    Nat.cast_one,one_mul] at t
  exact sub_eq_iff_eq_add'.mpr t

#print axioms diff_ok
end SP03.SymCubic
end

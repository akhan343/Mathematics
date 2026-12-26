module
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic

/-! Exact right inverses for residue minors. A column of the product
occupies a 28-bit digit. The two factors have 10-bit entries and the
contraction has at most 255 terms, so no carries cross the digits. -/
@[expose] public section
namespace SP03.SymHidden
open Matrix
set_option maxHeartbeats 1000000

abbrev F := ZMod 1009
abbrev base : ℕ := 2^28
def read (w i : ℕ) := (w >>> (10*i)) % 1024
def digit (w j : ℕ) := (w >>> (28*j)) % base
def row (a : Array ℕ) (i : ℕ) := a[i]?.getD 0

def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + base * pack n (fun k => f (k+1))

def fits : ℕ → ℕ → Bool
  | 0, w => w == 0
  | n+1, w => decide (w % base < 1024) && fits n (w >>> 28)

theorem digit_next (w j : ℕ) : digit w (j+1) = digit (w >>> 28) j := by
  rw [digit,digit,show 28*(j+1) = 28 + 28*j by omega,Nat.shiftRight_add]

theorem fits_ok {n w : ℕ} (h : fits n w = true) :
    w = pack n (digit w) ∧ ∀ j < n, digit w j < 1024 := by
  induction n generalizing w with
  | zero => simpa [fits,pack] using h
  | succ n ih =>
    rw [fits,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨e,b⟩ := ih h.2
    constructor
    · rw [pack,funext (digit_next w),← e]
      change w = w%base + base*(w >>> 28)
      rw [Nat.shiftRight_eq_div_pow]
      exact (Nat.mod_add_div _ _).symm
    · intro j hj
      cases j with
      | zero => exact h.1
      | succ j => rw [digit_next]; exact b _ (by omega)

theorem pack_add (n c : ℕ) (f g : ℕ → ℕ) :
    pack n f + c * pack n g = pack n (fun k => f k + c*g k) := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,pack,pack,Nat.mul_add,add_add_add_comm,mul_left_comm c base,← Nat.mul_add,ih]

def contract : ℕ → ℕ → Array ℕ → ℕ
  | 0, _, _ => 0
  | k+1, w, b => contract k w b + read w k * row b k

def dot (k w : ℕ) (b : Array ℕ) (j : ℕ) :=
  ∑ i : Fin k, read w i.val * digit (row b i.val) j

theorem contract_ok (n k w : ℕ) (b : Array ℕ) (h : ∀ i < k, fits n (row b i) = true) :
    contract k w b = pack n (dot k w b) := by
  induction k with
  | zero =>
    have z (m : ℕ) : pack m (fun _ => 0) = 0 := by
      induction m with
      | zero => rfl
      | succ m ih => rw [pack,ih]; simp
    have e : dot 0 w b = fun _ => 0 := by funext j; simp [dot]
    rw [contract,e,z]
  | succ k ih =>
    rw [contract,ih (fun i j => h i (by omega)),(fits_ok (h k (by omega))).1,pack_add]
    apply congrArg (pack n)
    funext j
    rw [dot,dot,Fin.sum_univ_castSucc (n:=k)]
    rfl

theorem dot_lt {n : ℕ} (hn : n < 256) (w : ℕ) (b : Array ℕ)
    (h : ∀ i < n, fits n (row b i) = true) (j : ℕ) (hj : j < n) :
    dot n w b j < base := by
  have g : dot n w b j ≤ ∑ _ : Fin n, 1024 * 1024 := by
    apply Finset.sum_le_sum
    intro i _
    exact Nat.mul_le_mul (Nat.mod_lt _ (by decide : 0 < 1024)).le
      ((fits_ok (h i.val i.isLt)).2 j hj).le
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at g
  exact g.trans_lt ((Nat.mul_lt_mul_of_pos_right hn (by decide : 0 < 1024*1024)))

def checkRow : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | n+1, i, j, w =>
    (w % base % 1009 == if i=j then 1 else 0) && checkRow n i (j+1) (w >>> 28)

theorem checkRow_ok {n i j k : ℕ} {f : ℕ → ℕ} (h : ∀ l < n, f l < base)
    (c : checkRow n i j (pack n f) = true) (hk : k < n) :
    (f k : F) = if i=j+k then 1 else 0 := by
  induction n generalizing j k f with
  | zero => omega
  | succ n ih =>
    rw [checkRow,pack,Bool.and_eq_true,beq_iff_eq,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (h 0 (by omega)),Nat.shiftRight_eq_div_pow,
      Nat.add_mul_div_left _ _ (by decide : 0<base),Nat.div_eq_of_lt (h 0 (by omega)),zero_add] at c
    cases k with
    | zero =>
      rw [← ZMod.natCast_mod,c.1,Nat.add_zero]
      split <;> simp
    | succ k =>
      rw [show j+k.succ = j+1+k by omega]
      exact ih (f:=fun l => f (l+1)) (fun l hl => h _ (by omega)) c.2 (by omega)

def all (n : ℕ) (p : ℕ → Bool) := (List.range n).all p
theorem each {n : ℕ} {p : ℕ → Bool} (t : all n p=true) (i : ℕ) (hi : i<n) : p i=true :=
  List.all_eq_true.mp t i (List.mem_range.mpr hi)

def check (n : ℕ) (a b : Array ℕ) :=
  decide (n<256) && all n (fun i => fits n (row b i)) &&
    all n (fun i => checkRow n i 0 (contract n (row a i) b))

def mat (n : ℕ) (a : Array ℕ) : Matrix (Fin n) (Fin n) F :=
  of fun i j => read (row a i.val) j.val

def padded (n : ℕ) (a : Array ℕ) : Matrix (Fin n) (Fin n) F :=
  of fun i j => digit (row a i.val) j.val

theorem inverse_ok {n : ℕ} {a b : Array ℕ} (c : check n a b = true) :
    mat n a * padded n b = 1 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at c
  have h := each c.1.2
  ext i j
  have r := each c.2 i.val i.isLt
  rw [contract_ok n n _ b h] at r
  have t := checkRow_ok (dot_lt c.1.1 _ b h) r j.isLt
  simpa only [dot,Nat.cast_sum,Nat.cast_mul,Nat.zero_add,Fin.val_inj,
    Matrix.mul_apply,mat,padded,of_apply,Matrix.one_apply] using t

theorem det_ok {n : ℕ} {a b : Array ℕ} (c : check n a b = true) :
    (mat n a).det ≠ 0 :=
  by
    let : Fact (1 < 1009) := ⟨by decide⟩
    exact Matrix.det_ne_zero_of_right_inverse (inverse_ok c)

#print axioms det_ok
end SP03.SymHidden

module
public import FR09.SkewDouble
import Mathlib.Tactic

/-! Count Hamming distances by reducing packed base-512 digits modulo 511.
A set digit denotes -1 and the diagonal starts at +1. -/
@[expose] public section
namespace FR09.Bits
open Finset Matrix

def check : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && check n f

theorem checked {f : ℕ → Bool} {n : ℕ} (h : check n f) (i : ℕ) (hi : i < n) : f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [check, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he|hl
    · exact he.symm ▸ h.1
    · exact ih h.2 hl

def bit (x i : ℕ) := (x >>> (9*i)) % 512
def Valid (n x : ℕ) := n < 511 ∧ x < 2^(9*n) ∧ ∀ i < n, bit x i ≤ 1

theorem bit_xor (x y i : ℕ) : bit (x ^^^ y) i = (bit x i ^^^ bit y i) := by
  unfold bit
  rw [Nat.shiftRight_xor_distrib,show 512 = 2^9 by decide,Nat.xor_mod_two_pow]

lemma Valid.xor {x y n : ℕ} (hx : Valid n x) (hy : Valid n y) : Valid n (x ^^^ y) := by
  refine ⟨hx.1,Nat.xor_lt_two_pow hx.2.1 hy.2.1,?_⟩
  intro i hi
  rw [bit_xor]
  have hf := Nat.xor_lt_two_pow (n := 1) (x := bit x i) (y := bit y i)
    (hx.2.2 i hi |>.trans_lt (by decide)) (hy.2.2 i hi |>.trans_lt (by decide))
  exact Nat.le_of_lt_succ hf

theorem pop_eq {n x : ℕ} (h : Valid n x) : x%511 = ∑ j : Fin n, bit x j.val := by
  induction n generalizing x with
  | zero =>
    have hx : x < 1 := by simpa using h.2.1
    simp [Nat.lt_one_iff.mp hx]
  | succ n ih =>
    have hs (j : ℕ) : bit x (j+1) = bit (x/512) j := by
      unfold bit
      rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,
        Nat.mul_succ,pow_add,mul_comm (2^(9*j)),show 2^9 = (512:ℕ) by decide]
    have hy : Valid n (x/512) := by
      refine ⟨Nat.lt_of_succ_lt h.1,?_,fun i hi => ?_⟩
      · rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 512)]
        have hx := h.2.1
        rw [Nat.mul_succ,pow_add] at hx
        exact hx
      · rw [← hs]
        exact h.2.2 _ (Nat.succ_lt_succ hi)
    have hu : x / 512 % 511 ≤ n := by
      rw [ih hy]
      calc
        _ ≤ ∑ _j : Fin n, (1:ℕ) := Finset.sum_le_sum fun j _ => hy.2.2 j.val j.isLt
        _ = n := by simp
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ,hs,← ih hy]
    have hb := h.2.2 0 (Nat.zero_lt_succ n)
    simp [bit] at hb ⊢
    have hn := h.1
    have := Nat.mod_add_div x 512
    have h2 := Nat.mod_add_div (x/512) 511
    omega

def test (n : ℕ) (skew : Bool) (w : ℕ → ℕ) :=
  decide (n < 511) && check n fun i =>
    decide (w i < 2^(9*n)) && bit (w i) i == 0 && n == 2*(w i%511)+1 &&
    check n fun j => decide (bit (w i) j ≤ 1) && ((i == j) ||
      ((bit (w i) j != bit (w j) i) == skew &&
       n + 2*(bit (w i) j + bit (w j) i) == 2*((w i ^^^ w j)%511)+1))

noncomputable section
variable {n : ℕ} {skew : Bool} {w : ℕ → ℕ}

def sign (x i : ℕ) : ℂ := 1 - 2*(bit x i : ℂ)
def H (n : ℕ) (w : ℕ → ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => sign (w i.val) j.val

lemma star_sign (x j : ℕ) : star (sign x j) = sign x j := by simp [sign]

lemma sum_sign {x n : ℕ} (h : Valid n x) :
    ∑ j : Fin n, sign x j.val = n - 2*↑(x%511 : ℕ) := by
  simp [sign, sum_sub_distrib, ← mul_sum,pop_eq h]

lemma row_ok (h : test n skew w) (i : Fin n) :
    (bit (w i.val) i.val = 0 ∧ n = 2*(w i.val%511)+1) ∧ Valid n (w i.val) := by
  rw [test,Bool.and_eq_true,decide_eq_true_eq] at h
  have hc := checked h.2 i.val i.isLt
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
  refine ⟨⟨hc.1.1.2,hc.1.2⟩,h.1,hc.1.1.1,?_⟩
  intro j hj
  have hh := checked hc.2 j hj
  rw [Bool.and_eq_true,decide_eq_true_eq] at hh
  exact hh.1

lemma pair_ok (h : test n skew w) (i j : Fin n) (hij : i ≠ j) :
    (bit (w i.val) j.val != bit (w j.val) i.val) = skew ∧
    n + 2*(bit (w i.val) j.val + bit (w j.val) i.val) =
      2*((w i.val ^^^ w j.val)%511)+1 := by
  rw [test,Bool.and_eq_true] at h
  have ht := checked h.2 i.val i.isLt
  rw [Bool.and_eq_true] at ht
  have hc := checked ht.2 j.val j.isLt
  rw [Bool.and_eq_true] at hc
  have hn : i.val ≠ j.val := fun e => hij (Fin.ext e)
  simpa only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,hn,false_or] using hc.2

lemma bin (h : test n skew w) (i j : Fin n) :
    bit (w i.val) j.val = 0 ∨ bit (w i.val) j.val = 1 := by
  have := (row_ok h i).2.2.2 j.val j.isLt
  omega

lemma sign_xor (h : test n skew w) (i k j : Fin n) :
    sign (w i.val) j.val * sign (w k.val) j.val = sign (w i.val ^^^ w k.val) j.val := by
  unfold sign
  rw [bit_xor]
  rcases bin h i j with ha|ha <;> rcases bin h k j with hb|hb <;> rw [ha,hb] <;> norm_num
def phase (s : Bool) : ℂ := if s then Complex.I else 1
def core (n : ℕ) (w : ℕ → ℕ) (s : Bool) := phase s • (H n w - 1)

lemma diag (h : test n skew w) (i : Fin n) : core n w skew i i = 0 := by
  simp [core,H,sign,(row_ok h i).1.1]

lemma side (h : test n skew w) (i j : Fin n) (hij : i ≠ j) :
    core n w skew i j = phase skew ∨ core n w skew i j = -phase skew := by
  rcases bin h i j with he|he <;> norm_num [core,H,hij,sign,he]

lemma herm (h : test n skew w) : (core n w skew)ᴴ = core n w skew := by
  ext i j
  rw [conjTranspose_apply]
  by_cases hij : i = j
  · subst j; rw [diag h,star_zero]
  have hh := (pair_ok h i j hij).1
  rw [← hh]
  simp only [core,H,Matrix.smul_apply,Matrix.sub_apply,one_apply_ne hij,
    one_apply_ne (Ne.symm hij),Matrix.of_apply,sign,phase,smul_eq_mul]
  rcases bin h i j with ha|ha <;> rcases bin h j i with hb|hb <;>
    norm_num [ha,hb,Complex.star_def]

lemma rows (h : test n skew w) : core n w skew * allOne (Fin n) = 0 := by
  rw [core,Matrix.smul_mul,Matrix.sub_mul,one_mul]
  have he : H n w * allOne (Fin n) = allOne (Fin n) := by
    ext i j
    simp only [Matrix.mul_apply,H,Matrix.of_apply,allOne,mul_one,sum_sign (row_ok h i).2]
    have e := congrArg (Nat.cast : ℕ → ℂ) (row_ok h i).1.2
    push_cast at e
    linear_combination e
  rw [he,sub_self,smul_zero]

lemma gram (h : test n skew w) : (H n w - 1)*(H n w - 1)ᴴ =
    (n:ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - allOne (Fin n) := by
  rw [conjTranspose_sub,conjTranspose_one,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.mul_one,Matrix.one_mul]
  ext i j
  simp only [Matrix.sub_apply,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,
    conjTranspose_apply,H,of_apply,allOne,star_sign,sign_xor h i j,
    sum_sign ((row_ok h i).2.xor (row_ok h j).2)]
  by_cases hij : i = j
  · subst j
    simp [sign,(row_ok h i).1.1]
  · rw [one_apply_ne hij]
    have he := congrArg (Nat.cast : ℕ → ℂ) (pair_ok h i j hij).2
    push_cast at he
    unfold sign
    linear_combination he

lemma square (h : test n skew w) : core n w skew * core n w skew =
    (n:ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - allOne (Fin n) := by
  conv_lhs => rhs; rw [← herm h]
  have he : phase skew * star (phase skew) = 1 := by
    cases skew <;> simp [phase]
  rw [core,conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,he,one_smul,gram h]

theorem skew_core (h : test n true w) : HasSkew n := by
  refine ⟨Fin n,inferInstance,inferInstance,core n w true,Fintype.card_fin n,
    herm h,diag h,?_,rows h,?_⟩
  · intro i j hij
    exact side h i j hij
  · rw [Fintype.card_fin,square h]

theorem graph (h : test n false w) (hn : 1 ≤ n) : ExistsETF n := by
  have he := graph_etf (ι := Fin n) (by simpa using hn) (herm h) (diag h)
    (fun i j hj => side h i j hj) (rows h) (by rw [Fintype.card_fin,square h])
  simpa using he

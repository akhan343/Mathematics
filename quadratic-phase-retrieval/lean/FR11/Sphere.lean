module

public import FR11.Eight
public import Mathlib.Tactic.LinearCombination

/-!
# Spherical measurements and the spectral decoder

The trilinear identity below proves both the signal norm formula and
a uniform gap in the symmetric eigenvalue problem used for reconstruction.
-/

@[expose] public section
noncomputable section
open Finset Matrix

namespace FR11.Certificate
variable {d n : ℕ}

def forms (A : Family ℝ d n) (x y : Vec d) : Vec n :=
  fun a => x ⬝ᵥ (A a *ᵥ y)

def back (A : Family ℝ d n) (w : Fin n → ℤ) (z : Vec n) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ a, ((w a : ℝ) * z a) • A a

theorem back_dot (A : Family ℝ d n) (w : Fin n → ℤ) (z : Vec n) (x y : Vec d) :
    x ⬝ᵥ (back A w z *ᵥ y) = ∑ a, (w a : ℝ) * z a * forms A x y a := by
  simp only [back, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul,
    smul_eq_mul, forms]

theorem forms_self (A : Family ℝ d n) (x : Vec d) : forms A x x = quad A x := by
  funext a
  simp [forms, quad, star_trivial]

theorem dot_self (x : Vec d) : x ⬝ᵥ x = energy x := by simp only [energy, sq, dotProduct]

def delta (i j : Fin d) : ℤ := if i = j then 1 else 0

def cubic (A : Tables d n) (w : Fin n → ℤ) (c : ℤ) : Prop :=
  ∀ i j k l, moment A w i j k l + moment A w j l k i + moment A w l i k j =
    c * (delta i j * delta k l + delta j l * delta k i + delta l i * delta k j)

private def tri (T : Fin d → Fin d → Fin d → ℤ) (x y z : Vec d) : ℝ :=
  ∑ i, ∑ j, ∑ l, (T i j l : ℝ) * x i * y j * z l

private theorem tri_cycle (T : Fin d → Fin d → Fin d → ℤ) (x y z : Vec d) :
    tri T y z x = tri (fun i j l => T j l i) x y z := by
  unfold tri
  conv_lhs => enter [2, j]; rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem tri_cycle' (T : Fin d → Fin d → Fin d → ℤ) (x y z : Vec d) :
    tri T z x y = tri (fun i j l => T l i j) x y z := by
  rw [tri_cycle T y z x, tri_cycle _ x y z]

private theorem expand_back (A : Tables d n) (w : Fin n → ℤ) (x y z : Vec d) (k : Fin d) :
    (back (toFamily A) w (forms (toFamily A) x y) *ᵥ z) k =
      tri (fun i j l => moment A w i j k l) x y z := by
  simp only [back, sum_mulVec, smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [forms, toFamily, Matrix.mulVec, dotProduct, of_apply, tri, moment, Int.cast_sum, Int.cast_mul,
    sum_mul, mul_sum]
  conv_rhs => enter [2, i]; rw [sum_comm]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private theorem expand_dot (x y z : Vec d) (k : Fin d) (c : ℤ) :
    c * (x ⬝ᵥ y) * z k = tri (fun i j l => c * (delta i j * delta k l)) x y z := by
  simp only [tri, delta, Int.cast_ite, Int.cast_zero,
    mul_ite, ite_mul, mul_one, zero_mul, mul_zero, Fintype.sum_ite_eq,
    dotProduct, mul_sum, sum_mul]
  exact sum_congr rfl fun _ _ => by ring

private theorem tri_add (T U : Fin d → Fin d → Fin d → ℤ) (x y z : Vec d) :
    tri T x y z + tri U x y z = tri (fun i j l => T i j l + U i j l) x y z := by
  simp only [tri, Int.cast_add, add_mul, sum_add_distrib]

theorem cubic.trilinear {A : Tables d n} {w : Fin n → ℤ} {c : ℤ} (h : cubic A w c)
    (x y z : Vec d) :
    (back (toFamily A) w (forms (toFamily A) x y) *ᵥ z) +
    (back (toFamily A) w (forms (toFamily A) y z) *ᵥ x) +
    (back (toFamily A) w (forms (toFamily A) z x) *ᵥ y) =
    ((c : ℝ) * (x ⬝ᵥ y)) • z + ((c : ℝ) * (y ⬝ᵥ z)) • x + ((c : ℝ) * (z ⬝ᵥ x)) • y := by
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, expand_back, expand_dot]
  rw [tri_cycle _ x y z, tri_cycle' _ x y z, tri_cycle _ x y z, tri_cycle' _ x y z,
    tri_add, tri_add, tri_add, tri_add]
  congr 1
  funext i j l
  rw [h]; ring

end FR11.Certificate

namespace FR11.Eight
open Certificate

def w (a : Fin 12) : ℤ := weights (Fin.castAdd 12 a)

def tensor (a : Fin 12) : Fin 8 → Fin 8 → ℤ := data (Fin.castAdd 12 a)

def decoder (z : Vec 12) := back family w z

set_option maxRecDepth 8000 in
set_option maxHeartbeats 50000000 in
theorem cubic_check : cubic tensor w 72 := by
  unfold cubic moment
  simp only [Fin.sum_univ_def]
  decide +kernel

theorem trilinear (x y z : Vec 8) :
    (decoder (forms family x y) *ᵥ z) + (decoder (forms family y z) *ᵥ x) +
      (decoder (forms family z x) *ᵥ y) =
    (72 * (x ⬝ᵥ y)) • z + (72 * (y ⬝ᵥ z)) • x + (72 * (z ⬝ᵥ x)) • y := by
  have h := cubic_check.trilinear x y z
  norm_num only [Int.cast_ofNat] at h
  exact h

theorem eigenvector (x : Vec 8) :
    decoder (quad family x) *ᵥ x = (72 * energy x) • x := by
  have h := trilinear x x x
  rw [forms_self, dot_self] at h
  funext i
  have hi := congrFun h i
  simp only [Pi.add_apply] at hi
  linarith

def size (z : Vec 12) : ℝ := ∑ a, (w a : ℝ) * z a ^ 2

theorem radius (x : Vec 8) : size (quad family x) = 72 * (energy x)^2 := by
  have h := congrArg (fun y => x ⬝ᵥ y) (eigenvector x)
  simp only [decoder, back_dot, forms_self, dotProduct_smul, smul_eq_mul, dot_self,
    mul_assoc, ← sq] at h
  exact h

theorem lower (x y : Vec 8) :
    12 * energy x * energy y ≤ size (forms family x y) := by
  have h := identity x y
  unfold sqSum at h
  rw [Fin.sum_univ_add (a := 12) (b := 12)] at h
  rw [← h]
  refine add_le_of_nonpos_right ?_
  have hn : ∀ a : Fin 12, weights (Fin.natAdd 12 a) ≤ 0 := by decide +kernel
  exact sum_nonpos fun a _ => mul_nonpos_of_nonpos_of_nonneg
    (Int.cast_nonpos.mpr (hn a)) (sq_nonneg _)

theorem spectral_gap (x y : Vec 8) (h : x ⬝ᵥ y = 0) :
    y ⬝ᵥ (decoder (quad family x) *ᵥ y) ≤ 48 * energy x * energy y := by
  have ht := congrArg (fun v => y ⬝ᵥ v) (trilinear x x y)
  have hs : forms family y x = forms family x y := by
    funext a
    exact bilinear_symm (hermitian a) y x
  simp only [forms_self, hs, dot_self, h, dotProduct_comm y x, mul_zero, zero_smul,
    add_zero, dotProduct_add, dotProduct_smul, smul_eq_mul] at ht
  have hb : y ⬝ᵥ (decoder (forms family x y) *ᵥ x) = size (forms family x y) := by
    rw [decoder, back_dot, hs]
    simp only [size, sq, mul_assoc]
  rw [hb] at ht
  linarith [lower x y]

end FR11.Eight


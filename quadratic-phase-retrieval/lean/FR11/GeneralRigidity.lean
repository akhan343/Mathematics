module

public import FR11.GeneralClifford

/-!
# Cardinality obstructions at the optimal squared gain

Polarization gives anticommuting involutions inside the traceless kernel.
The trace divisibility statement bounds their number in every dimension.
-/

@[expose] public section

noncomputable section

open Matrix Complex

namespace FR11.Stability

open Pauli

variable {d m n : ℕ}

abbrev Traceless (A : Family ℂ d m) := LinearMap.ker (augmented A)

def represent (A : Family ℂ d m) : Traceless A →ₗ[ℝ] Mat d :=
  (hermitize d).comp (Traceless A).subtype

theorem represent_ne {A : Family ℂ d m} {x : Traceless A} (hx : x ≠ 0) :
    represent A x ≠ 0 := by
  intro he
  exact hx (Subtype.ext (hermitize_injective (he.trans (map_zero (hermitize d)).symm)))

structure Saturated (A : Family ℂ d m) : Prop where
  herm : ∀ j, (A j).IsHermitian
  contraction : Contractive A
  stable : Stable A (1 - 2 / (d : ℝ))

variable {A : Family ℂ d m}

theorem Saturated.square_ne (h : Saturated A) {x : Traceless A} (hx : x ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ represent A x * represent A x = (a : ℂ) • (1 : Mat d) := by
  obtain ⟨ht,hk⟩ := augmented_kernel h.herm x.property
  exact scalar_square h.contraction h.stable (hermitize_hermitian _) ht hk (represent_ne hx)

theorem Saturated.square (h : Saturated A) (x : Traceless A) :
    ∃ a : ℂ, represent A x * represent A x = a • (1 : Mat d) := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  obtain ⟨a, _, ha⟩ := h.square_ne hx
  exact ⟨a,ha⟩

theorem Saturated.unit_scale (h : Saturated A) {x : Traceless A} (hx : x ≠ 0) :
    ∃ c : ℝ, represent A (c • x) * represent A (c • x) = 1 := by
  obtain ⟨a,ha,he⟩ := h.square_ne hx
  refine ⟨(Real.sqrt a)⁻¹, ?_⟩
  have hr : (Real.sqrt a)⁻¹ * (Real.sqrt a)⁻¹ * a = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt ha.le, inv_mul_cancel₀ ha.ne']
  rw [map_smul, Matrix.smul_mul, Matrix.mul_smul, he, smul_smul,
    RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  have he' := congrArg Complex.ofReal hr
  simp only [Complex.ofReal_mul, Complex.ofReal_one] at he'
  change ((↑((Real.sqrt a)⁻¹ * (Real.sqrt a)⁻¹) : ℂ) * a) • (1 : Mat d) = 1
  rw [Complex.ofReal_mul, he', one_smul]

theorem Saturated.anti_of_trace (h : Saturated A) (hd : 0 < d)
    {x y : Traceless A} (ht : (trace (represent A x * represent A y)).re = 0) :
    represent A x * represent A y = -(represent A y * represent A x) := by
  obtain ⟨a,ha⟩ := h.square x
  obtain ⟨b,hb⟩ := h.square y
  obtain ⟨c,hc⟩ := h.square (x + y)
  let X := represent A x
  let Y := represent A y
  have hz : X * Y + Y * X = (c - a - b) • (1 : Mat d) := by
    rw [map_add, add_mul, mul_add, mul_add] at hc
    rw [sub_smul, sub_smul, ← hc, ← ha, ← hb]
    unfold X Y
    abel
  have hhx : X.IsHermitian := hermitize_hermitian _
  have hhy : Y.IsHermitian := hermitize_hermitian _
  have hreal : star (trace (X * Y)) = trace (X * Y) := by
    rw [← trace_conjTranspose, conjTranspose_mul, hhx.eq, hhy.eq, trace_mul_comm]
  have hzero : trace (X * Y) = 0 := by
    rw [← Complex.conj_eq_iff_re.mp hreal]
    exact (congrArg Complex.ofReal ht).trans Complex.ofReal_zero
  have hh := congrArg Matrix.trace hz
  rw [trace_add, trace_mul_comm Y X, hzero, zero_add, trace_smul,
    trace_one, Fintype.card_fin, smul_eq_mul] at hh
  have h0 := (mul_eq_zero.mp hh.symm).resolve_right
    (show (d : ℂ) ≠ 0 by exact_mod_cast hd.ne')
  rw [h0, zero_smul] at hz
  exact eq_neg_of_add_eq_zero_left hz

def contractions (xs : Fin n → Traceless A) : Traceless A →ₗ[ℝ] (Fin n → ℝ) where
  toFun y i := (trace (represent A y * represent A (xs i))).re
  map_add' y z := by funext i; simp [add_mul]
  map_smul' c y := by funext i; simp [Complex.real_smul]

theorem extend_family (xs : Fin n → Traceless A)
    (h : n < Module.finrank ℝ (Traceless A)) :
    ∃ y : Traceless A, y ≠ 0 ∧ contractions xs y = 0 := by
  by_contra! he
  have hi : Function.Injective (contractions xs) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun y hy => by_contra fun hn => he y hn hy
  have hr := LinearMap.finrank_le_finrank_of_injective (f := contractions xs) hi
  rw [Module.finrank_pi, Fintype.card_fin] at hr
  exact h.not_ge hr

theorem Saturated.generators (h : Saturated A) (hd : 0 < d)
    (n : ℕ) (hn : n ≤ Module.finrank ℝ (Traceless A)) :
    ∃ xs : Fin n → Traceless A, Involutions (represent A ∘ xs) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨xs,hx⟩ := ih (by omega)
    obtain ⟨y,hy,ht⟩ := extend_family xs hn
    obtain ⟨c,hc⟩ := h.unit_scale hy
    let ys : Fin (n+1) → Traceless A := Fin.cons (α := fun _ => Traceless A) (c • y) xs
    have hanti (i : Fin n) :
        represent A (c • y) * represent A (xs i) =
          -(represent A (xs i) * represent A (c • y)) := by
      apply h.anti_of_trace hd
      exact congrFun ((contractions xs).map_smul c y |>.trans (by rw [ht, smul_zero])) i
    refine ⟨ys, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact hc
      | succ i => exact hx.squares i
    · intro i j hne
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (hne rfl).elim
        | succ j => exact hanti j
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (neg_eq_iff_eq_neg.mp (hanti i).symm)
        | succ j => exact hx.anti i j (fun he => hne (congrArg Fin.succ he))

theorem Saturated.divisibility (h : Saturated A) (hd : 0 < d)
    (k : ℕ) (hk : 2*k ≤ Module.finrank ℝ (Traceless A)) : 2^k ∣ d := by
  obtain ⟨_,hg⟩ := h.generators hd (2*k) hk
  exact hg.divisor k le_rfl

theorem Saturated.even_of_traceless (h : Saturated A)
    (hk : 0 < Module.finrank ℝ (Traceless A)) : 2 ∣ d := by
  let _ := Module.finrank_pos_iff.mp hk
  obtain ⟨x,hx⟩ := exists_ne (0 : Traceless A)
  obtain ⟨c,hc⟩ := h.unit_scale hx
  exact even_of_generator hc (augmented_kernel h.herm (c • x).property).1

/-- Required measurement budget at squared lower gain `1 - 2/d`. -/
def stableCount (d : ℕ) : ℕ :=
  if 2 ∣ d then d*d - (2 * d.factorization 2 + 2) else d*d - 1

theorem Saturated.count (h : Saturated A) (hd : 0 < d) : stableCount d ≤ m := by
  have hn := augmented_nullity A
  unfold stableCount
  split
  · have hq := h.divisibility hd (Module.finrank ℝ (Traceless A) / 2) (by omega)
    have hb := (Nat.prime_two.pow_dvd_iff_le_factorization hd.ne').mp hq
    unfold Traceless at hb
    omega
  · rename_i ho
    have hz : ¬ 0 < Module.finrank ℝ (Traceless A) := fun he =>
      ho (h.even_of_traceless he)
    unfold Traceless at hz
    omega

end FR11.Stability

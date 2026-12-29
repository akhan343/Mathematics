module

public import FR11.General
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Odd-dimensional obstruction

The determinant along a quadratic path from a basis vector to its
negative changes sign. The path stays away from zero. No assumption on
the inertia of a measuring matrix enters this proof.
-/

@[expose] public section

noncomputable section

open Matrix

namespace FR11

variable {d m : ℕ}

/-- The matrix of the first argument of `B` with the second fixed. -/
def pencil (A : Family ℝ d m) (v : Fin d → ℝ) : Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun j i => (A j *ᵥ v) i

theorem pencil_injective {A : Family ℝ d m} (hn : Nonsingular A)
    {v : Fin d → ℝ} (hv : v ≠ 0) : Function.Injective (pencil A v).mulVec := by
  change Function.Injective (pencil A v).mulVecLin
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  apply Or.resolve_right (hn u v _) hv
  intro j
  rw [dotProduct_comm]
  exact congrFun hu j

theorem pencil_det_ne_zero {A : Family ℝ d d} (hn : Nonsingular A)
    {v : Fin d → ℝ} (hv : v ≠ 0) : (pencil A v).det ≠ 0 :=
  ((isUnit_iff_isUnit_det _).mp
    (mulVec_injective_iff_isUnit.mp (pencil_injective hn hv))).ne_zero

/-- An odd determinant obstructs a square target, even without symmetry. -/
theorem not_nonsingular_odd (hd : 1 < d) (ho : Odd d) (A : Family ℝ d d) :
    ¬ Nonsingular A := by
  intro hn
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, hd⟩
  let v : ℝ → Fin d → ℝ :=
    fun t i => if i = i₀ then 1 - 2 * t else if i = i₁ then t * (1 - t) else 0
  have hne : ∀ t, v t ≠ 0 := by
    intro t h
    have h0 := congrFun h i₀
    have h1 := congrFun h i₁
    have hij : i₁ ≠ i₀ := by simp [i₁, i₀]
    simp only [v, ite_eq_left rfl, ite_eq_right hij, Pi.zero_apply] at h0 h1
    have ht : t = 1 / 2 := by linarith
    norm_num [ht] at h1
  have hneg : v 1 = -v 0 := by
    funext i
    simp only [v, Pi.neg_apply]
    split_ifs <;> norm_num
  have hc : Continuous v := by
    apply continuous_pi
    intro i
    unfold v
    by_cases h : i = i₀
    · simp only [ite_eq_left h]
      fun_prop
    · by_cases h' : i = i₁
      · simp only [ite_eq_right h, ite_eq_left h']
        fun_prop
      · simp only [ite_eq_right h, ite_eq_right h']
        exact continuous_const
  let f := fun t => (pencil A (v t)).det
  have hf : Continuous f := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro j i
    exact (continuous_apply i).comp
      ((continuous_const (y := A j)).matrix_mulVec hc)
  have hp : pencil A (v 1) = -pencil A (v 0) := by
    rw [hneg]
    ext j i
    simp [pencil, mulVec_neg]
  have he : f 1 = -f 0 := by
    unfold f
    rw [hp, det_neg, Fintype.card_fin, ho.neg_one_pow, neg_one_mul]
  have hm : (0 : ℝ) ∈ Set.uIcc (f 0) (f 1) := by
    rw [he, Set.mem_uIcc]
    rcases le_total (f 0) 0 with h | h
    · exact Or.inl ⟨h, neg_nonneg.mpr h⟩
    · exact Or.inr ⟨neg_nonpos.mpr h, h⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_uIcc hf.continuousOn hm
  exact pencil_det_ne_zero hn (hne t) ht

theorem Feasible.odd_bound (hd : 1 < d) (ho : Odd d) (h : Feasible ℝ d m) : d + 1 ≤ m := by
  have hl := h.real_bound
  by_contra! he
  have hmd : m = d := by omega
  subst m
  obtain ⟨A, hA, hr⟩ := h
  exact not_nonsingular_odd hd ho A ((retrieves_iff_nonsingular hA).mp hr)

theorem lower_odd (hd : 1 < d) (ho : Odd d) : d + 1 ≤ minimum ℝ d :=
  Feasible.odd_bound hd ho minimum_feasible

theorem seven_lower : 8 ≤ minimum ℝ 7 :=
  lower_odd (by decide) (by exact ⟨3, rfl⟩)

end FR11

module
public import FR09.Basic
import Mathlib.Tactic

/-! Vector formulation, including the frame operator applied to every vector. -/
@[expose] public section
noncomputable section
namespace FR09
open Matrix

abbrev Ambient (d : ℕ) := EuclideanSpace ℂ (Fin d)
variable {d : ℕ}

structure VectorETF (v : Fin (2*d) → Ambient d) : Prop where
  unit : ∀ i, ‖v i‖ = 1
  tight : ∀ x : Ambient d, ∑ i, inner ℂ (v i) x • v i = (2:ℂ) • x
  angle : ∀ i j, i ≠ j → ‖inner ℂ (v i) (v j)‖ ^ 2 = 1 / (2*d-1 : ℝ)

def columns (V : Matrix (Fin d) (Fin (2*d)) ℂ) (i : Fin (2*d)) : Ambient d :=
  WithLp.toLp 2 (fun k => V k i)

variable (V : Matrix (Fin d) (Fin (2*d)) ℂ)

theorem inner_column (i j : Fin (2*d)) :
    inner ℂ (columns V i) (columns V j) = (Vᴴ * V) i j := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, columns, Matrix.mul_apply, mul_comm]

theorem operator_column (x : Ambient d) (k : Fin d) :
    (∑ i, inner ℂ (columns V i) x • columns V i) k = ((V * Vᴴ) *ᵥ x.ofLp) k := by
  let p : Ambient d →ₗ[ℂ] ℂ := PiLp.projₗ 2 _ k
  change p (∑ i, inner ℂ (columns V i) x • columns V i) = _
  rw [map_sum, ← Matrix.mulVec_mulVec]
  simp [p,EuclideanSpace.inner_eq_star_dotProduct, dotProduct, columns, Matrix.mulVec, mul_comm]

theorem vector_iff_matrix : VectorETF (columns V) ↔ ETF V := by
  have e (i) : (Vᴴ * V) i i = 1 ↔ ‖columns V i‖ = 1 := by
    rw [← inner_column, inner_self_eq_norm_sq_to_K]
    constructor
    · intro h
      have hn : ‖columns V i‖ ^ 2 = 1 := by
        have hh := congrArg Complex.re h
        simpa [sq] using hh
      nlinarith [norm_nonneg (columns V i)]
    · intro h
      simp [h]
  constructor
  · intro hv
    refine ⟨fun i => (e i).mpr (hv.unit i), ?_, ?_⟩
    · ext k j
      let x : Ambient d := WithLp.toLp 2 (Pi.single j 1)
      have h := operator_column V x k
      rw [hv.tight] at h
      simpa [x,Matrix.mulVec,dotProduct,Pi.single_apply,Matrix.one_apply] using h.symm
    · intro i j hij
      rw [← inner_column]
      exact hv.angle i j hij
  · intro hm
    refine ⟨fun i => (e i).mp (hm.unitDiag i), ?_, ?_⟩
    · intro x
      ext k
      rw [operator_column,hm.tight,Matrix.smul_mulVec,one_mulVec]
      rfl
    · intro i j hij
      rw [inner_column]
      exact hm.angle i j hij

theorem vectors_iff : (∃ v : Fin (2*d) → Ambient d, VectorETF v) ↔ ExistsETF d := by
  constructor
  · rintro ⟨v,hv⟩
    let U : Matrix (Fin d) (Fin (2*d)) ℂ := .of fun k i => v i k
    exact ⟨U, (vector_iff_matrix U).mp hv⟩
  · rintro ⟨U,hU⟩
    exact ⟨columns U,(vector_iff_matrix U).mpr hU⟩

theorem vectors_iff_conference (hd : 1 ≤ d) :
    (∃ v : Fin (2*d) → Ambient d, VectorETF v) ↔
      ∃ C : Matrix (Fin (2*d)) (Fin (2*d)) ℂ, Conference C :=
  vectors_iff.trans (existsETF_iff hd)

theorem conjecture_iff_vectors :
    Conjecture ↔ ∀ d : ℕ, 2 ≤ d → ∃ v : Fin (2*d) → Ambient d, VectorETF v := by
  simp only [Conjecture,vectors_iff]

end FR09

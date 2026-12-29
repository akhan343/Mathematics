module
public import FR11.Positive
public import FR11.General

/-! # Passing to a coordinate hyperplane, including the quantitative bound -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace FR11
open Certificate
variable {𝕜 : Type*} [RCLike 𝕜] {d m : ℕ}

def trim (A : Family 𝕜 (d+1) m) : Family 𝕜 d m :=
  fun a => (A a).submatrix Fin.castSucc Fin.castSucc

def pad (x : Fin d → 𝕜) : Fin (d+1) → 𝕜 := Fin.snoc x 0

theorem trim_form (A : Family 𝕜 (d+1) m) (x y : Fin d → 𝕜) (a : Fin m) :
    star (pad x) ⬝ᵥ (A a *ᵥ pad y) = star x ⬝ᵥ (trim A a *ᵥ y) := by
  simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, Pi.star_apply, pad,
    Fin.snoc_castSucc, Fin.snoc_last, star_zero, mul_zero, zero_mul,
    add_zero, trim, submatrix_apply]

theorem trim_hermitian {A : Family 𝕜 (d+1) m} (hA : ∀ a, (A a).IsHermitian) :
    ∀ a, (trim A a).IsHermitian := fun a => (hA a).submatrix _

theorem trim_retrieves {A : Family 𝕜 (d+1) m} (hA : Retrieves A) : Retrieves (trim A) := by
  intro x y he
  have hf : quad A (pad x) = quad A (pad y) := by
    funext a
    rw [quad, quad, trim_form, trim_form]
    exact congrFun he a
  obtain ⟨c, hc, h⟩ := hA _ _ hf
  refine ⟨c, hc, ?_⟩
  funext i
  simpa only [Pi.smul_apply, pad, Fin.snoc_castSucc] using congrFun h i.castSucc

theorem minimum_step : minimum 𝕜 d ≤ minimum 𝕜 (d+1) := by
  obtain ⟨A, hA, hr⟩ := minimum_feasible (𝕜 := 𝕜) (d := d+1)
  exact minimum_le ⟨trim A, trim_hermitian hA, trim_retrieves hr⟩

theorem energy_pad (x : Vec d) : energy (pad x) = energy x := by
  unfold energy
  rw [Fin.sum_univ_castSucc]
  simp [pad]

namespace Seven

def family : Family ℝ 7 12 := trim Eight.family

theorem hermitian : ∀ a, (family a).IsHermitian := trim_hermitian Eight.hermitian

theorem retrieves : Retrieves family := trim_retrieves Eight.retrieves

theorem feasible : Feasible ℝ 7 12 := ⟨family, hermitian, retrieves⟩

theorem upper : minimum ℝ 7 ≤ 12 := minimum_le feasible

theorem separation (x y : Vec 7) :
    (2 : ℝ) / 5 * energy x * energy y ≤ energy (forms family x y) := by
  have h : forms Eight.family (pad x) (pad y) = forms family x y := by
    funext a
    simpa only [star_trivial, forms, family] using trim_form Eight.family x y a
  rw [← h, ← energy_pad x, ← energy_pad y]
  exact Eight.separation _ _

theorem definite_retrieves : Retrieves (trim Eight.definite) :=
  trim_retrieves Eight.definite_retrieves

theorem all_positive (a : Fin 12) : (trim Eight.definite a).PosDef :=
  (Eight.all_positive a).submatrix (Fin.castSucc_injective 7)

end Seven
end FR11


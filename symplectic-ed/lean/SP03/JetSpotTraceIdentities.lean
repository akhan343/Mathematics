module
public import SP03.JetSpotEval
public import SP03.JetFrameEquality

/-! The four bilinear identities of the radical-free trace frame.
No angular or trace assumptions are needed. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetSpot
open Matrix JetFrame
set_option maxHeartbeats 2400000

theorem trace_identities {d : Idx 4 → ℂ} {u : ℂ} (hf : (fx d u).det ≠ 0) :
    let P := px d u
    (P 2 1)ᵀ = P 2 1 ∧
    (P 1 1)ᵀ * P 2 1 = P 2 1 * P 1 1 ∧
    (P 0 1)ᵀ = P 2 1 * (P 1 3 - (1/2:ℂ) • (P 1 1 * P 1 2)) ∧
    P 2 3 = (1/2:ℂ) • (P 2 1 * P 1 2) := by
  let F₀ := fx d u
  let S := sx d u
  let T := (nx u)ᵀ * (aD d*aD d + bD d*bD d) * nx u
  let H := (nx u)ᵀ * (aD d*bD d) * vx u
  let J := (nx u)ᵀ * (aD d*aD d + bD d*bD d) * vx u
  have sf : F₀ᵀ=F₀ := trans_P d (nx u) (nx u)
  have st : Tᵀ=T := trans_A d (nx u) (nx u)
  have ss : Sᵀ=S := by
    change (F₀⁻¹)ᵀ=F₀⁻¹
    rw [transpose_nonsing_inv,sf]
  have l : F₀*S=1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hf)
  have r : S*F₀=1 := mul_eq_one_comm.mp l
  intro P
  have b : P 2 1 = (-1/2:ℂ) • F₀ := rfl
  have m : P 1 1 = Complex.I • (S*T) := rfl
  have y : P 1 2 = (2:ℂ) • (S*H) := rfl
  have z : P 1 3 = Complex.I • (S*J) := rfl
  have x : P 0 1 = (-Complex.I/2) • (Jᵀ-Hᵀ*S*T) := rfl
  have w : P 2 3 = (-1/2:ℂ) • H := rfl
  rw [b,m,y,z,x,w]
  simp only [transpose_smul,transpose_sub,transpose_mul,transpose_transpose,ss,sf,st,
    Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_assoc,l,Matrix.one_mul]
  rw [Matrix.mul_assoc T S F₀,r,Matrix.mul_one]
  refine ⟨trivial,?_,?_,?_⟩ <;> module

#print axioms trace_identities
end SP03.Series.JetSpot
end

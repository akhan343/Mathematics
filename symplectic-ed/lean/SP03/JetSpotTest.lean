module
public import SP03.JetSpotSample
public import SP03.JetFrameSpin

/-! Modular conditions for a stationary angular root. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetSpot
open Matrix JetFrame
set_option maxHeartbeats 3500000

def nn (i t : K) := rawN (1-t^2) (i*(1+t^2)) (2*t)
def vv (i t : K) := rawV (1-t^2) (i*(1+t^2)) (2*t)
def ff (i t : K) := (nn i t)ᵀ * prod * nn i t
def ss (i t : K) := (ff i t)⁻¹
def grid (i t : K) := reduced i prod squares (nn i t) (vv i t) (ss i t)
def qq (i t : K) := (-2:K) • ss i t

def safe (i t : K) :=
  1-t^2 ≠ 0 ∧ (ff i t).det ≠ 0 ∧ (grid i t 1 1).det ≠ 0 ∧ (grid i t 1 1).trace ≠ 0

def good (i t : K) := safe i t ∧ axis (grid i t) (qq i t) = 0 ∧
    spinSkew (grid i t) (qq i t) ≠ 0 ∧ spinSlope (grid i t) (qq i t) ≠ 0

theorem control {i : K} (e : i=4 ∨ i=13) :
    safe i 2 ∧ axis (grid i 2) (qq i 2) ≠ 0 := by
  have a : test i := by rcases e with rfl|rfl; exact both.1; exact both.2
  obtain ⟨j,x,k,l,v⟩ := a
  have u : ss i 2 = invF i := by
    change (matF i)⁻¹ = _
    rw [← Matrix.one_mul (matF i)⁻¹,← x,Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr j),Matrix.mul_one]
  rw [safe,grid,qq,u]
  exact ⟨⟨by decide +kernel,j,k,l⟩,v.trans_ne (by decide +kernel : (2:K)≠0)⟩

#print axioms control

end SP03.Series.JetSpot
end

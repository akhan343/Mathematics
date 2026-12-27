module
public import RA18.Derivative
@[expose] public section

noncomputable section
namespace RA18.Volume

/-- The cubic obtained after taking all but three reciprocal derivatives
and dividing out their leading factorial. -/
def desc3 (r : ℕ) (M : ℕ → ℝ) (x : ℝ) :=
  M r - 3*x*M (r-1)/r + 6*x^2*M (r-2)/((r:ℝ)*(r-1)) -
    6*x^3*M (r-3)/((r:ℝ)*(r-1)*(r-2))

end RA18.Volume

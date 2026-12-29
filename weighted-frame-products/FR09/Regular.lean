module
public import FR09.Quartic

/-! A regularized quartic system. The Fourier data already absorb the sign of
the quadratic Gauss sum. Use epsilon = 1 in the supplementary calculation. -/
@[expose] public section
noncomputable section
namespace FR09.Reg

def one (h p D e δ z s r b : ℝ) : Prop :=
  z^2 + h^2*s^2 + δ*(r^2+p^2*b^2) = 1 ∧
  z*s = D*r*b + e*(r^2-p^2*b^2)

def good (L h p D e δ z s r b Z S R B : ℝ) : Prop :=
  one h p D e δ z s r b ∧
  one h p D e δ Z S R B ∧
  (1-h^2)*(L*s^2+S^2) = L+1 ∧
  L*(z*r-p^3*δ^2*s*b)+(Z*R-p^3*δ^2*S*B) = 0 ∧
  L*(z*b-p*δ^2*s*r)+(Z*B-p*δ^2*S*R) = 0 ∧
  L*(r*b-p*δ*z*s)+(R*B-p*δ*Z*S) = 0

def Sol (L h p D e δ : ℝ) : Prop :=
  ∃ z s r b Z S R B : ℝ, good L h p D e δ z s r b Z S R B

end FR09.Reg

import TauCeti.Geometry.RealAlgebraic.Projection.Integer
namespace RA17
open MvPolynomial
inductive Budget {ι : Type} : ℕ → ℕ → MvPolynomial ι ℤ → Prop
  | zero : Budget 0 0 0
  | one : Budget 0 1 1
  | neg {D H p} : Budget D H p → Budget D H (-p)
  | add {D H K p q} : Budget D H p → Budget D K q → Budget D (H+K) (p+q)
  | varMul {D H p} (i : ι) : Budget D H p → Budget (D+1) H (X i * p)
  | mono {D H D' H' p} : Budget D H p → D ≤ D' → H ≤ H' → Budget D' H' p

def stepD (D : ℕ) := D + (D+D)*D
def stepH (D H : ℕ) := H + (D+D).factorial * ((D+1)*H+1)^(D+D)
end RA17

module
public import SP03.DiagPoleLeft

/-! A triangular change of scalar parameters for the finite part of the normal pair. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPole
open Matrix Gauge.Plane.Pole
set_option maxHeartbeats 2500000

structure Plan (K : Type) where
  u : K
  b : K
  c : K
  n : K
  s : K
  z : K
  o : K
  p : K
  q : K

namespace Plan
variable {K : Type} [Field K]
def finitePart (i : K) (x : Plan K) : Bl K :=
  !![0, i*x.u, i*x.b, i*x.c;
     -2, i*x.n, -i*x.n*x.z, x.z+i*(x.p*x.z+x.q);
     0, -i*x.n*x.s, i*x.n*(x.s*x.z-1)-2*x.o,
       x.s*x.z-1-i*(x.s*(x.p*x.z+x.q)-x.p);
     0,0,0,1]

def solve (M : Bl ℂ) : Plan ℂ :=
  let n := -e*M 1 1
  let s := -M 2 1 / M 1 1
  let z := -M 1 2 / M 1 1
  let t := -e*(M 1 3-z)
  let p := s*t - e*(M 2 3+1-z*s)
  ⟨-e*M 0 1,-e*M 0 2,-e*M 0 3,n,s,z,
    (e*n*(s*z-1)-M 2 2)/2,p,t-p*z⟩

theorem solved (M : Bl ℂ) (r : ∀ k, M 3 k = ![0,0,0,1] k)
    (c : ∀ k, M k 0 = ![0,-2,0,0] k) (w : M 1 1 ≠ 0) : (solve M).finitePart e=M := by
  have t := e2
  have b := mul_inv_cancel₀ w
  ext i j
  fin_cases i <;> fin_cases j <;> simp [finitePart,solve,r,c,div_eq_mul_inv] <;> grind only

end Plan

namespace Pair
def config (p : Pair) := Plan.solve p.data
theorem realize (p : Pair) : p.D * p.R=p.L * (p.config.finitePart e) := by
  have k : p.r ≠ 0 := inv_ne_zero p.cross
  have l : p.data 1 1 ≠ 0 := by
    rw [p.v_entry]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) k) p.trace
  rw [config,Plan.solved p.data p.last p.first l,p.model]
end Pair

end SP03.Series.DiagPole
end

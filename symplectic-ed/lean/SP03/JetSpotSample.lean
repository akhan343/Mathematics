module
public import SP03.JetSpotAxis

/-! A finite nonvanishing test with both images of the imaginary unit. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetSpot
open Matrix JetFrame
set_option maxHeartbeats 3500000

def sample : Idx 4 → K := Sum.elim ![15,2,9,15] ![7,14,10,16]
def xp : K := 1 - (2:K)^2
def yp (i : K) := i*(1+(2:K)^2)
def zp : K := 2*2
def rawN (x y z : K) : Matrix (Fin 4) (Fin 2) K := !![1,0;0,-x;-z/x,-y;y/x,-z]
def rawV (x y z : K) : Matrix (Fin 4) (Fin 2) K :=
  !![1/2,0;0,-1/(2*x);z/(2*x),y/(2*x*x);-y/(2*x),z/(2*x*x)]
def n (i : K) := rawN xp (yp i) zp
def v (i : K) := rawV xp (yp i) zp
def prod := diagonal (fun j : Fin 4 => sample (.inl j)*sample (.inr j))
def squares := diagonal (fun j : Fin 4 => sample (.inl j)^2+sample (.inr j)^2)
def matF (i : K) := (n i)ᵀ * prod * n i
def invF (i : K) : B K := !![7,12*i;12*i,14]
def frame (i : K) := reduced i prod squares (n i) (v i) (invF i)
def test (i : K) :=
  (matF i).det ≠ 0 ∧ invF i * matF i = 1 ∧
    (frame i 1 1).det ≠ 0 ∧ (frame i 1 1).trace ≠ 0 ∧
    axis (frame i) ((-2:K) • invF i) = 2

set_option maxRecDepth 10000 in
theorem both : test 4 ∧ test 13 := by
  unfold test axis canonical baseS baseZ Jet.lyapRight Jet.lyapLeft
  simp only [det_fin_two,trace_fin_two]
  decide +kernel

#print axioms both

end SP03.Series.JetSpot
end

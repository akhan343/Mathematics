module
public import SP03.JetSpotLift

/-! A separate diagonal at the trace boundary. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetSpot.Trace
open Matrix JetFrame
set_option maxHeartbeats 3500000

def sample : Idx 4 → K := Sum.elim ![7,2,3,1] ![4,12,14,15]
def prod := diagonal (fun j : Fin 4 => sample (.inl j)*sample (.inr j))
def squares := diagonal (fun j : Fin 4 => sample (.inl j)^2+sample (.inr j)^2)
def ff (i t : K) := (nn i t)ᵀ * prod * nn i t
def ss (i t : K) := (ff i t)⁻¹
def grid (i t : K) := reduced i prod squares (nn i t) (vv i t) (ss i t)
def qq (i t : K) := (-2:K) • ss i t
def angles : Fin 4 → K := ![3,6,11,14]

def safe (i t : K) := 1-t^2≠0 ∧ (ff i t).det≠0
def good (i t : K) := safe i t ∧ (grid i t 1 1).det≠0 ∧ (grid i t 1 1).trace=0

set_option maxRecDepth 14000 in
theorem check (i : K) (h : i=4 ∨ i=13) :
    (safe i 2 ∧ (grid i 2 1 1).trace≠0) ∧ ∀ j, good i (angles j) := by
  rcases h with rfl|rfl <;>
    simp only [good,safe,grid,ss,Matrix.inv_def,Ring.inverse_eq_inv,adjugate_fin_two,
      det_fin_two,trace_fin_two] <;> decide +kernel

theorem angles_inj : Function.Injective angles := by
  intro a b
  exact (by decide +kernel : ∀ a b, angles a = angles b → a = b) a b

#print axioms check

end SP03.Series.JetSpot.Trace
end

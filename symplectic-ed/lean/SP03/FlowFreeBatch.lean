module
public import SP03.FlowFreeRun

/-! Combining the finite integer checks without exposing the inverse arrays in the theorem. -/
@[expose] public section
noncomputable section
namespace SP03.FlowFree
open Matrix PrimeLift Triple.FourSplit.FlowOrbit
set_option maxHeartbeats 2500000

def Checked (d x : ℕ) := ∃ u, verify d x u = true
def Batch (d : ℕ) (xs : List ℕ) := ∀ x ∈ xs, Checked d x

theorem nil (d : ℕ) : Batch d [] := by simp [Batch]
theorem cons {d x : ℕ} {xs : List ℕ} (h : Checked d x) (t : Batch d xs) :
    Batch d (x::xs) := by
  intro y e
  rcases List.mem_cons.mp e with rfl|w
  · exact h
  exact t _ w
theorem join {d : ℕ} {xs ys : List ℕ} (h : Batch d xs) (t : Batch d ys) :
    Batch d (xs++ys) := by
  intro y e
  exact (List.mem_append.mp e).elim (h y) (t y)

end SP03.FlowFree
end

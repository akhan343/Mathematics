module
public import FR11.Projective
public import FR11.HopfPositive

/-! # Positive definite measurements give rational embeddings in all the new dimensions -/
@[expose] public section
noncomputable section
open Matrix Topology
namespace FR11.RationalMap
open Certificate

def RationalEmbedding (d m : ℕ) : Prop :=
  ∃ (A : Family ℝ d (m+1)) (k : Fin (m+1)), (∀ i, (A i).PosDef) ∧
    Retrieves A ∧ IsClosedEmbedding (descend A k) ∧
    ∀ x : Vec d, x ≠ 0 → ∀ v : Vec d,
      (∀ i, deriv (fun t : ℝ => ratio A k (x + t • v) i) 0 = 0) → ∃ t : ℝ, v = t • x

theorem of_posDef {d m : ℕ} (A : Family ℝ d (m+1))
    (hA : ∀ i, (A i).PosDef) (hr : Retrieves A) : RationalEmbedding d m :=
  ⟨A,0,hA,hr,embedding A 0 (hA _) hr,
    fun _ hx => tangent A 0 (hA _) (fun i => (hA i).isHermitian) hr hx⟩

theorem multiples (n : ℕ) (hn : 2 ≤ n) :
    RationalEmbedding (4*n) (8*n-5) ∧ RationalEmbedding (4*n-1) (8*n-5) := by
  have h := Hopf.Generic.positive n hn
  have h' := Hopf.Generic.positive_prev n hn
  rw [show 8*n-4 = 8*n-5+1 by omega] at h h'
  obtain ⟨A,hA,hr⟩ := h
  obtain ⟨B,hB,hs⟩ := h'
  exact ⟨of_posDef A hA hr, of_posDef B hB hs⟩

#print axioms of_posDef
#print axioms multiples

end FR11.RationalMap

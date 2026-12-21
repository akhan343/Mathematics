module
public import SP03.JetLift

/-! A finite sufficient test for the six fixed directions, with no determinant hypothesis. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open Matrix
set_option maxHeartbeats 3500000

open DiagPhase.FlowPole DiagPhase
variable {d : Idx 4 → ℂ} {V : ComplexMat 4} {i : Kind}

def spacing (i : Kind) := widthL (rep i)
def height : Kind → ℕ
  | .inr (.inr _) => 3
  | _ => 1

def count (i : Kind) := spacing i + 3 * height i + 1

theorem sizes (i : Kind) :
    count i = Sum.elim (fun _ => 7) (Sum.elim (fun _ => 6) (fun _ => 14)) i := by
  rcases i with i|i|i <;> rfl

theorem marks (i : Kind) :
    0 < ((spacing i:ℚ))⁻¹ ∧ (spacing i:ℚ) * (spacing i:ℚ)⁻¹ = 1 ∧
    -(height i:ℚ) * (spacing i:ℚ)⁻¹ = rateL (rep i) := by
  rcases i with i|i|i <;> norm_num [spacing,height,rep,widthL,rateL]

def Fixed (d : Idx 4 → ℂ) (i : Kind) :=
  ∃ (V : ComplexMat 4) (c : ℂ) (A : Fin (count i) → ComplexMat 4),
    FreeRay d V ∧ c ≠ 0 ∧ A ⟨0,by unfold count; omega⟩ = c • standard d i ∧
    RightFinite.check (spacing i) (height i) (diagonal d) V A

theorem Fixed.exampleOf (a : AlgebraicIndependent ℚ d) (j : Fixed d i) :
    FixedExample d i := by
  obtain ⟨V,c,A,h,n,z,t⟩ := j
  obtain ⟨l,u,v⟩ := marks i
  obtain ⟨Z,k,x,e⟩ := finite_lift (h.joint a) l t
  rw [u] at k
  rw [v] at x e
  exact ⟨V,h,Z,c,k,x,n,e.trans z⟩

theorem fixed_iff (a : AlgebraicIndependent ℚ d) (i : Kind) :
    FixedExample d i ↔
    ∃ (V : ComplexMat 4) (c : ℂ) (X : Mat 4 F), FreeRay d V ∧ c ≠ 0 ∧
      low (rateL (rep i)) X ∧ part (rateL (rep i)) X = c • standard d i ∧
      low (1-rateL (rep i)+(spacing i:ℚ)⁻¹) (rightEqs (ray d V) X) := by
  constructor
  · rintro ⟨V,h,X,c,k,x,n,z⟩
    exact ⟨V,c,X,h,n,x,z,by rw [right_zero k]; exact low_zero _⟩
  rintro ⟨V,c,X,h,n,x,z,e⟩
  have r : rateL (rep i) ≤ 0 := by
    rcases i with i|i|i <;> norm_num [rep,rateL]
  obtain ⟨Y,k,w⟩ := lift_right (h.joint a) (marks i).1 zero_le_one r x e
  obtain ⟨u,v⟩ := agree (marks i).1 x w
  exact ⟨V,h,Y,c,k,u,n,v.trans z⟩

#print axioms sizes
#print axioms Fixed.exampleOf
#print axioms fixed_iff

end SP03.Series.Jet
end

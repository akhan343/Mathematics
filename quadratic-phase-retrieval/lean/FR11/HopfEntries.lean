module
public import FR11.HopfMatrices

/-! # Integer entries of the four-block example -/

@[expose] public section
noncomputable section
open scoped Quaternion
namespace FR11.Hopf.Four

private def small (q : V) : Prop := q.imI ∈ ({-2,-1,0,1,2} : Set ℝ) ∧
    q.imJ ∈ ({-2,-1,0,1,2} : Set ℝ) ∧ q.imK ∈ ({-2,-1,0,1,2} : Set ℝ)

private def good (x y : Space) : Prop :=
  small (cross I x.1 y.1) ∧ small (cross J x.2 y.2) ∧ small (cross K (x.1+x.2) (y.1+y.2)) ∧
  small (cross (-I) (x.1+p*x.2) (y.1+p*y.2))

set_option maxHeartbeats 8000000 in
private theorem basis_entries (i j : Fin 8) :
    good (eight (Pi.single i 1)) (eight (Pi.single j 1)) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [good,small,cross,I,J,K,p,eight,Pi.single_apply]

private theorem good_bound (x y : Space) (h : good x y) (k : Fin 12) :
    B x y k ∈ ({-2,-1,0,1,2} : Set ℝ) := by
  rcases h with ⟨⟨h₁,h₂,h₃⟩,⟨h₄,h₅,h₆⟩,⟨h₇,h₈,h₉⟩,⟨h₁₀,h₁₁,h₁₂⟩⟩
  fin_cases k <;> assumption

theorem entries (k : Fin 12) (i j : Fin 8) :
    family eight k i j ∈ ({-2,-1,0,1,2} : Set ℝ) :=
  good_bound _ _ (basis_entries i j) k

private theorem restrict_basis (i : Fin 7) :
    seven (Pi.single i 1) = eight (Pi.single i.castSucc 1) := by
  fin_cases i <;> ext <;> norm_num [seven,eight,Pi.single_apply]

theorem entries_seven (k : Fin 12) (i j : Fin 7) :
    family seven k i j ∈ ({-2,-1,0,1,2} : Set ℝ) := by
  change B (seven (Pi.single i 1)) (seven (Pi.single j 1)) k ∈ _
  rw [restrict_basis,restrict_basis]
  exact entries k _ _

#print axioms entries
#print axioms entries_seven

end FR11.Hopf.Four

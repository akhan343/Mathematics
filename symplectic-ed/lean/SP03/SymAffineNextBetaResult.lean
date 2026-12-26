module
public import SP03.SymAffineNextBetaCheck2
public import SP03.SymAffineNextBetaCheck3
public import SP03.SymAffineNextBetaCheck4

/-! Specialize the conversion to each of the three multiplication tables.
The coefficient checks are complete. The remaining hypotheses specify the
images of the chosen quintics in the quotient. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.Next.Beta
open High.Dense SymRank
open SymHidden (row)
set_option maxHeartbeats 1600000
set_option maxRecDepth 15000

variable {A5 : ℕ → Alg}

theorem valid2
    (e : ∀ j : Fin 1421, g 1 * image (four (Fin.castAdd 433 j)) = eval 4226 (row B2 j.val) A5)
    (d : ∀ u < 803, A5 u - eval 1569 (row C u) P ∈ sector 4)
    (id : ∀ u < 1569, A5 (803+u) = P u)
    (tail : ∀ u < 1854, A5 (2372+u) ∈ sector 4) :
    High.Beta.Valid High.Beta.a1 1 :=
  valid (fun j hj => row_good (table ok2) j (by omega)) (table okC) check2 e d id tail

theorem valid3
    (e : ∀ j : Fin 1421, g 2 * image (four (Fin.castAdd 433 j)) = eval 4226 (row B3 j.val) A5)
    (d : ∀ u < 803, A5 u - eval 1569 (row C u) P ∈ sector 4)
    (id : ∀ u < 1569, A5 (803+u) = P u)
    (tail : ∀ u < 1854, A5 (2372+u) ∈ sector 4) :
    High.Beta.Valid High.Beta.a2 2 :=
  valid (fun j hj => row_good (table ok3) j (by omega)) (table okC) check3 e d id tail

theorem valid4
    (e : ∀ j : Fin 1421, g 3 * image (four (Fin.castAdd 433 j)) = eval 4226 (row B4 j.val) A5)
    (d : ∀ u < 803, A5 u - eval 1569 (row C u) P ∈ sector 4)
    (id : ∀ u < 1569, A5 (803+u) = P u)
    (tail : ∀ u < 1854, A5 (2372+u) ∈ sector 4) :
    High.Beta.Valid High.Beta.a3 3 :=
  valid (fun j hj => row_good (table ok4) j (by omega)) (table okC) check4 e d id tail

#print axioms valid2
#print axioms valid3
#print axioms valid4
end SP03.SymAffine.Next.Beta
end

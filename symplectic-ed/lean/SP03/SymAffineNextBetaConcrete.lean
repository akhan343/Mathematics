module
public import SP03.SymAffineNextBetaChecks

/-! The 803 concrete quintic relations give precisely the reduction
used in all three matrices of the closing pencil. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.Next.Beta
open High.Dense SymRank
open SymHidden (row)
set_option maxHeartbeats 1600000
set_option maxRecDepth 15000

theorem concrete {A5 : ℕ → Alg}
    (h : ∀ r < 803, eval 4226 (row J r) A5 = 0)
    (id : ∀ u < 1569, A5 (803+u) = P u)
    (tail : ∀ u < 1854, A5 (2372+u) ∈ sector 4) :
    ∀ u < 803, A5 u - eval 1569 (row C u) P ∈ sector 4 :=
  reduction (table okJ) (table okC) h checks id tail

#print axioms concrete
end SP03.SymAffine.Next.Beta
end

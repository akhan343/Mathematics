module
public import SP03.SymAffineNextFullLists
public import SP03.SymAffineNextFullLinear

/-! Integral-constant and linear columns of the marked system. -/
@[expose] public section
namespace SP03.SymAffine.Next.Full.Data
open SymmetricCut SymmetricCut.Compressed PrimeFiber PrimeLift SymRank SymHidden
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

theorem tail_ok : between 0 32 (tailTest cs) := segment (by decide +kernel)

theorem unit_ok : ∀ r : Fin 64, lin cs r.val 560 =
    -(Jm k) (Marked.pixel r).1 (Marked.pixel r).2 := by decide +kernel

end SP03.SymAffine.Next.Full.Data

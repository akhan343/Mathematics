module
public import SP03.SymBoundaryEdge

/-! The three binary signs in the order of the marked chart. Only the
compatibility of the coefficient tables with addition of signs is needed. -/
@[expose] public section
namespace SP03.SymBoundary.Tail.Cubic
open SymmetricCut.Place.TracePole.Macaulay.Steps

def tagN (i : ℕ) : ℕ := SymHidden.row
  #[0,0,0,0,0,0,0,0,0,16,8,24,2,18,10,26,0,16,8,24,2,18,10,26,0,16,8,24,2,18,10,26] i
def tag (i : Letter) := tagN i.val
def grade (k : Fin 400) := tag (links k).1 ^^^ tag (links k).2

def slotGrade (s : Slot 400) := tag s.1 ^^^ grade s.2

def jobGrade (t : ℕ) := tagN (t%32) ^^^ tagN (t/32%32) ^^^ tagN (t/1024%32)

end SP03.SymBoundary.Tail.Cubic
end

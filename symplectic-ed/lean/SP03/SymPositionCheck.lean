module
public import SP03.SymPositionData

/-! Verify each reverse index against the actual block columns, establish
that the eight grades are distinct, and check that all retained words
use the sentinel value. The general proof uses coverage and monochromaticity. -/
@[expose] public section
noncomputable section
namespace SP03.SymPosition
open SymHidden SymBoundary SymBoundary.Tail SymBoundary.Tail.Cubic
open SymmetricCut.Place.TracePole.Macaulay.Steps
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000

def decode (p : Bool) (z : ℕ) := idx p (z%32) (z/32)

theorem decode_slot (p : Bool) (s : Slot 400) :
    decode p (code s) = idx p s.1.val s.2.val := by
  have hi : s.1.val < 32 := s.1.isLt
  rw [decode,Cubic.code,show (32*s.2.val + s.1.val)%32 = s.1.val by omega,
    show (32*s.2.val + s.1.val)/32 = s.2.val by omega]

def label (blocks : ℕ → Block) (g : ℕ) := jobGrade (row (blocks g).sources 0)

def distinct (blocks : ℕ → Block) :=
  all 8 fun i => all 8 fun j => (label blocks i != label blocks j) || (i == j)

def indices (blocks : ℕ → Block) (p : Bool) :=
  all 8 fun g =>
    let b := blocks g
    decide (b.n ≤ 96) && all b.n fun j => decode p (row b.columns j) == j

def retained (words : Array ℕ) (p : Bool) :=
  all 2641 fun t =>
    let w := packedWord words t
    idx p (w%32) (w/32%400) == 127

theorem dist0 : distinct Part0.blocks = true := by decide +kernel
theorem dist1 : distinct Part1.blocks = true := by decide +kernel
theorem ind0 : indices Part0.blocks false = true := by decide +kernel
theorem ind1 : indices Part1.blocks true = true := by decide +kernel
theorem keep0 : retained Test0.words3 false = true := by decide +kernel
theorem keep1 : retained Test1.words3 true = true := keep0

structure Lookup (L : Lists) (p : Bool) (blocks : ℕ → Block) : Prop where
  find : ∀ k : Missing L, ∃ g : Fin 8, ∃ j : Fin (blocks g.val).n,
      row (blocks g.val).columns j.val = code k.val
  grades : all 8 (monoTest blocks) = true
  unique : distinct blocks = true
  index : indices blocks p = true
  absent : ∀ t, idx p (L.a3 t).1.val (L.a3 t).2.val = 127

theorem lookup0 : Lookup ordinary false Part0.blocks := by
  refine ⟨?_,monochrome0,dist0,ind0,fun t => beq_iff_eq.mp (each keep0 _ t.isLt)⟩
  intro k
  obtain ⟨t,e⟩ := cover0 k
  obtain ⟨g,j,h⟩ := routed route0 t
  exact ⟨g,j,h.trans e⟩

theorem lookup1 : Lookup mixed true Part1.blocks := by
  refine ⟨?_,monochrome1,dist1,ind1,fun t => beq_iff_eq.mp (each keep1 _ t.isLt)⟩
  intro k
  obtain ⟨t,e⟩ := cover1 k
  obtain ⟨g,j,h⟩ := routed route1 t
  exact ⟨g,j,h.trans e⟩

#print axioms lookup0
#print axioms lookup1
end SP03.SymPosition
end

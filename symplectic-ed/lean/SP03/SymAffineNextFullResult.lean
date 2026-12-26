module
public import SP03.SymAffineNextFullSmall
public import SP03.SymAffineNextFullNames
public import SP03.SymAffineNextFullTail
public import SP03.SymAffineNextFullRoutes
public import SP03.SymAffineNextFullWitness

/-! Exact projected products for every remaining ordered quartic input.
The coefficient of a retained word is one of 524 parallel lanes. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.Next.Full
open SymmetricCut SymmetricCut.Compressed SymRank PrimeFiber SymHidden MvPolynomial
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

theorem words_ok : between 0 h (named Data.pivs) :=
  (join (names Data.output0 (by decide))
  (join (names Data.output100 (by decide))
  (join (names Data.output200 (by decide))
  (join (names Data.output300 (by decide))
  (join (names Data.output400 (by decide))
  (join (names Data.output500 (by decide))
  (join (names Data.output600 (by decide))
  (join (names Data.output700 (by decide))
  (join (names Data.output800 (by decide))
  (join (names Data.output900 (by decide))
  (join (names Data.output1000 (by decide))
  (join (names Data.output1100 (by decide))
  (join (names Data.output1200 (by decide))
  (join (names Data.output1300 (by decide))
  (join (names Data.output1400 (by decide))
  (join (names Data.output1500 (by decide))
  (join (names Data.output1600 (by decide))
  (join (names Data.output1700 (by decide))
  (names Data.output1800 (by decide))))))))))))))))))))

def C (i : Fin 11) (j : Fin 433) (r : Fin 1854) : k :=
  digit (Data.out r.val) (pos i j.val)

theorem image_action (i : Fin 11) (j : Fin 433) (hj : j.val < count4 i) :
    image (X (Marked.anchor i) * three j) = ∑ r : Fin 1854, C i j r • image (four r) := by
  rw [named_input Data.inputs_ok i j hj]
  exact solved Data.pairs_ok Data.route_ok Data.back_ok
    (relation Data.pairs_ok Data.col_ok Data.tail_ok Data.unit_ok) Data.small_ok Data.product_ok
    words_ok ⟨_,raised i j hj⟩

def Csmall (i : Fin 11) (j : Fin 433) (r : Fin 1854) : k :=
  entry Data.out (smallIndex Data.targets i j) r

theorem small_ok : between 0 108 (tiny Data.pivs Data.targets) :=
  segment (by decide +kernel)

theorem small_action (i : Fin 11) (j : Fin 433) (h : 9 ≤ i.val ∧ 379 ≤ j.val) :
    image (X (Marked.anchor i) * three j) = ∑ r : Fin 1854, Csmall i j r • image (four r) :=
  small_formula words_ok
    (solved Data.pairs_ok Data.route_ok Data.back_ok
      (relation Data.pairs_ok Data.col_ok Data.tail_ok Data.unit_ok) Data.small_ok Data.product_ok
      words_ok) small_ok i j h

#print axioms image_action
#print axioms small_action
end SP03.SymAffine.Next.Full
end

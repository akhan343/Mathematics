module
public import SP03.SymAffineNextPencilWords

/-! Connect the two compressed products to the existing nine extra
generators of the one-variable pencil. The inputs here are the checked
integers, the degree-five span, and three degree-five multiplication
tables modulo degree four. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.Next.P6
open SymmetricCut SymmetricCut.Compressed SymRank PrimeFiber High.Dense
open SymHidden (between)
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

structure Tests (y z t c a x w : Table) : Prop where
  vy : rightOK 1569 1717 y = true
  vz : rightOK 1569 1717 z = true
  vt : rightOK 1569 1717 t = true
  vc : rightOK 1497 1717 c = true
  vx : rightOK 1569 220 x = true
  vw : rightOK 1569 220 w = true
  by₁ : between 0 1421 (bottom High.Beta.a1 y)
  by₂ : between 0 1421 (bottom High.Beta.a2 z)
  by₃ : between 0 1421 (bottom High.Beta.a3 t)
  ty : between 0 148 (init y)
  tz : between 0 148 (P6.top High.Beta.a2 y z)
  tt : between 0 148 (P6.top High.Beta.a3 y t)
  comm : between 0 1497 (difference y z t c)
  inv : between 0 1497 (P6.inverse a c x w)
  tail : between 0 220 (retained x)
  mid : between 0 1421 (reduceY x w)
  u : between 0 220 uWord
  v : between 0 211 vWord
  ux : between 0 220 (xu x)
  uy : between 0 220 (yu w)
  vx' : between 0 211 (xv x)
  vy' : between 0 211 (yv w)

variable {y z t c a x w : Table}

theorem Tests.products (e : Tests y z t c a x w) (b : Leading) :
    Rows x 0 ∧ Rows w 1 ∧ Outputs := by
  have ay := second b.b1 e.by₁ e.ty
  have az := other b.b2 ay e.vy e.by₂ e.tz
  have at' := other b.b3 ay e.vy e.by₃ e.tt
  have r := commuting b ay az at' e.vy e.vz e.vt e.comm
  have v := reduce r e.vc e.inv
  have l := rows_x v e.tail
  have d := rows_y b.b1 v l e.vx e.mid
  exact ⟨l,d,checked b l d e.vx e.vw e.u e.v e.ux e.uy e.vx' e.vy'⟩

def Tests.inputs (e : Tests y z t c a x w) (b : Leading) (old : U₅ ≤ High.lowSpace) :
    Inputs Marked.chart := by
  have p := e.products b
  let d := Data.corrections
  exact close p.2.2 (cover old p.1 p.2.1) 0 1 rfl rfl short d.x d.y d.t d.z

theorem Tests.rank (e : Tests y z t c a x w) (b : Leading) (old : U₅ ≤ High.lowSpace) :
    Place.RankAtMost (data sample) 3652 :=
  residue_bound (High.dim_bound old) (e.inputs b old)

#print axioms Tests.products
#print axioms Tests.inputs
#print axioms Tests.rank
end SP03.SymAffine.Next.P6
end

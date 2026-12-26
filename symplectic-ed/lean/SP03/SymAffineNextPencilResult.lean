module
public import SP03.SymAffineNextPencilRank
public import SP03.SymAffineNextPencilBase
public import SP03.SymAffineNextPencilTop
public import SP03.SymAffineNextPencilComm
public import SP03.SymAffineNextPencilPivot
public import SP03.SymAffineNextPencilLower
public import SP03.SymAffineNextPencilRaw

/-! The leading degree-six relations and the closing pencil reduce the
affine rank problem to the preceding quintic stage. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.Next.P6
open SymmetricCut SymmetricCut.Compressed SymRank PrimeFiber
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

theorem tests : Tests Tables.y Tables.z Tables.t Tables.c Tables.a Tables.x Tables.w :=
  ⟨Tables.valid_y,Tables.valid_z,Tables.valid_t,Tables.valid_c,Tables.valid_x,Tables.valid_w,
    Tables.bottom_y,Tables.bottom_z,Tables.bottom_t,Tables.initial,Tables.top_z,Tables.top_t,
    Tables.subtract,Tables.solve,Tables.final_x,Tables.final_w,Tables.names_u,Tables.names_v,
    Tables.x_u,Tables.y_u,Tables.x_v,Tables.y_v⟩

theorem sixth (b : Leading) (old : U₅ ≤ High.lowSpace) :
    Pencil.step g U₅ ≤ High.highSpace :=
  cover old (tests.products b).1 (tests.products b).2.1

def inputs (b : Leading) (old : U₅ ≤ High.lowSpace) : Inputs Marked.chart :=
  tests.inputs b old

theorem rank (b : Leading) (old : U₅ ≤ High.lowSpace) :
    Place.RankAtMost (data sample) 3652 :=
  tests.rank b old

#print axioms tests
#print axioms sixth
#print axioms inputs
#print axioms rank
end SP03.SymAffine.Next.P6
end

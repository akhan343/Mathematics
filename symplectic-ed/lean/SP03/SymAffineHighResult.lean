module
public import SP03.SymAffineHighComputed
public import SP03.SymAffineNextBetaResult

/-! Three projected degree-five actions in the coordinates used for the
degree-six pencil. Each identity holds modulo the fourth filtered piece. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.High.Beta
set_option maxHeartbeats 1800000
set_option maxRecDepth 24000

theorem valid1 : Valid a1 1 :=
  Next.Beta.valid2 (A5:=A5) (verified.act 1 (by decide)) verified.projected same_low same_tail

theorem valid2 : Valid a2 2 :=
  Next.Beta.valid3 (A5:=A5) (verified.act 2 (by decide)) verified.projected same_low same_tail

theorem valid3 : Valid a3 3 :=
  Next.Beta.valid4 (A5:=A5) (verified.act 3 (by decide)) verified.projected same_low same_tail

#print axioms valid1
#print axioms valid2
#print axioms valid3
end SP03.SymAffine.High.Beta
end

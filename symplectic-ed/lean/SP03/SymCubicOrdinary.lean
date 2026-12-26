module
public import SP03.SymCubicCheck

/-! Kernel checks of the cubic recurrence and all commutations for the
ordinary trace test. -/
@[expose] public section
namespace SP03.SymCubic
open SymHidden SymBoundary.Tail.Cubic
set_option maxHeartbeats 60000000
set_option maxRecDepth 30000
set_option Elab.async false

theorem coords0_9 : between 1 9 (line store0 false) :=
  segment (by decide +kernel)

theorem coords0_16 : between 9 16 (line store0 false) :=
  segment (by decide +kernel)

theorem coords0_19 : between 16 19 (line store0 false) :=
  segment (by decide +kernel)

theorem coords0_21 : between 19 21 (line store0 false) :=
  segment (by decide +kernel)

theorem coords0_23 : between 21 23 (line store0 false) :=
  segment (by decide +kernel)

theorem coords0_25 : between 23 25 (line store0 false) :=
  segment (by decide +kernel)

theorem coords0_27 : between 25 27 (line store0 false) :=
  segment (by decide +kernel)

theorem coords0_29 : between 27 29 (line store0 false) :=
  segment (by decide +kernel)

theorem coords0_31 : between 29 31 (line store0 false) :=
  segment (by decide +kernel)

theorem coords0_32 : between 31 32 (line store0 false) :=
  segment (by decide +kernel)

theorem coords0_ : between 1 32 (line store0 false) :=
  (SymHidden.join coords0_9 (SymHidden.join coords0_16 (SymHidden.join coords0_19 (SymHidden.join coords0_21 (SymHidden.join coords0_23 (SymHidden.join coords0_25 (SymHidden.join coords0_27 (SymHidden.join coords0_29 (SymHidden.join coords0_31 coords0_32)))))))))

theorem block0_1 : between 0 1 (group store0 false Part0.blocks) :=
  segment (by decide +kernel)

theorem block0_2 : between 1 2 (group store0 false Part0.blocks) :=
  segment (by decide +kernel)

theorem block0_3 : between 2 3 (group store0 false Part0.blocks) :=
  segment (by decide +kernel)

theorem block0_4 : between 3 4 (group store0 false Part0.blocks) :=
  segment (by decide +kernel)

theorem block0_5 : between 4 5 (group store0 false Part0.blocks) :=
  segment (by decide +kernel)

theorem block0_6 : between 5 6 (group store0 false Part0.blocks) :=
  segment (by decide +kernel)

theorem block0_7 : between 6 7 (group store0 false Part0.blocks) :=
  segment (by decide +kernel)

theorem block0_8 : between 7 8 (group store0 false Part0.blocks) :=
  segment (by decide +kernel)

theorem block0_ : between 0 8 (group store0 false Part0.blocks) :=
  (SymHidden.join block0_1 (SymHidden.join block0_2 (SymHidden.join block0_3 (SymHidden.join block0_4 (SymHidden.join block0_5 (SymHidden.join block0_6 (SymHidden.join block0_7 block0_8)))))))

#print axioms coords0_
#print axioms block0_
end SP03.SymCubic
end

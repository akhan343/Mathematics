module
public import SP03.SymCubicCheck

/-! Kernel checks of the cubic recurrence and all commutations for the
mixed trace test. -/
@[expose] public section
namespace SP03.SymCubic
open SymHidden SymBoundary.Tail.Cubic
set_option maxHeartbeats 60000000
set_option maxRecDepth 30000
set_option Elab.async false

theorem coords1_9 : between 1 9 (line store1 true) :=
  segment (by decide +kernel)

theorem coords1_16 : between 9 16 (line store1 true) :=
  segment (by decide +kernel)

theorem coords1_19 : between 16 19 (line store1 true) :=
  segment (by decide +kernel)

theorem coords1_21 : between 19 21 (line store1 true) :=
  segment (by decide +kernel)

theorem coords1_23 : between 21 23 (line store1 true) :=
  segment (by decide +kernel)

theorem coords1_25 : between 23 25 (line store1 true) :=
  segment (by decide +kernel)

theorem coords1_27 : between 25 27 (line store1 true) :=
  segment (by decide +kernel)

theorem coords1_29 : between 27 29 (line store1 true) :=
  segment (by decide +kernel)

theorem coords1_31 : between 29 31 (line store1 true) :=
  segment (by decide +kernel)

theorem coords1_32 : between 31 32 (line store1 true) :=
  segment (by decide +kernel)

theorem coords1_ : between 1 32 (line store1 true) :=
  (SymHidden.join coords1_9 (SymHidden.join coords1_16 (SymHidden.join coords1_19 (SymHidden.join coords1_21 (SymHidden.join coords1_23 (SymHidden.join coords1_25 (SymHidden.join coords1_27 (SymHidden.join coords1_29 (SymHidden.join coords1_31 coords1_32)))))))))

theorem block1_1 : between 0 1 (group store1 true Part1.blocks) :=
  segment (by decide +kernel)

theorem block1_2 : between 1 2 (group store1 true Part1.blocks) :=
  segment (by decide +kernel)

theorem block1_3 : between 2 3 (group store1 true Part1.blocks) :=
  segment (by decide +kernel)

theorem block1_4 : between 3 4 (group store1 true Part1.blocks) :=
  segment (by decide +kernel)

theorem block1_5 : between 4 5 (group store1 true Part1.blocks) :=
  segment (by decide +kernel)

theorem block1_6 : between 5 6 (group store1 true Part1.blocks) :=
  segment (by decide +kernel)

theorem block1_7 : between 6 7 (group store1 true Part1.blocks) :=
  segment (by decide +kernel)

theorem block1_8 : between 7 8 (group store1 true Part1.blocks) :=
  segment (by decide +kernel)

theorem block1_ : between 0 8 (group store1 true Part1.blocks) :=
  (SymHidden.join block1_1 (SymHidden.join block1_2 (SymHidden.join block1_3 (SymHidden.join block1_4 (SymHidden.join block1_5 (SymHidden.join block1_6 (SymHidden.join block1_7 block1_8)))))))

#print axioms coords1_
#print axioms block1_
end SP03.SymCubic
end

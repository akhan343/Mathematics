module

public import RA17.Six.Kernel
public import RA17.Six.Reflection
public import RA17.Six.Rows

/-!
# The nineteen explicit trace measurements in size six

The generated coordinate map has a right inverse. Its kernel contains
the range of the pencil, so equality follows by rank-nullity.
-/

@[expose] public section
noncomputable section

namespace RA17.Six

open Module

theorem measure_nineteen : measure nineteen = sensing := measure_probes _

theorem ker_nineteen : LinearMap.ker (measure nineteen) = pencil.range := by
  rw [measure_nineteen]
  have hs := sensing.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sensing_surj,finrank_top,finrank_pi,
    Fintype.card_fin,dim_mat] at hs
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨u,rfl⟩
    exact LinearMap.mem_ker.mpr (sensing_pencil u)
  · rw [dim_range]; omega

/-- No distributional or genericity assumption on the input matrix. -/
theorem uniform_nineteen : Uniform 1 nineteen := by
  rw [uniform_iff_highRank (by decide : 2*1 ≤ 6),ker_nineteen]
  exact highRank

#print axioms measure_nineteen
#print axioms ker_nineteen
#print axioms uniform_nineteen

end RA17.Six

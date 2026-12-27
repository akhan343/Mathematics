module
public import RA18.SpinSharpMaps
public import RA18.SpinSharpT7
@[expose] public section
/-! Check every box using test 7. -/
noncomputable section
namespace RA18.Fourth.Spin.Sharp.T7
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_mediumTest_0_0 :
    ∀ i j k r, 0 < scale t6_8 t14_16 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_mediumTest_0_1 :
    ∀ i j k r, 0 < scale t6_8 t14_16 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem mediumTest_0 : Covers (Cube mediumTest) ⟨6,8⟩ ⟨14,16⟩ ⟨5,8⟩ :=
  two mediumTest_ok
    (terminal act6_8 act14_16 act5_8 signs_mediumTest_0_0)
    (terminal act6_8 act14_16 act5_8 signs_mediumTest_0_1)

end RA18.Fourth.Spin.Sharp.T7

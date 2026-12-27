module
public import RA18.SpinBlendMaps
public import RA18.SpinBlendT9
@[expose] public section
/-! Check every box using test 9. -/
noncomputable section
namespace RA18.Fourth.Spin.Blend.T9
open Box Map
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_loTest_0_0 :
    ∀ i j k r, 0 < scale t1_2 t0_2 t3_4 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_0_1 :
    ∀ i j k r, 0 < scale t1_2 t0_2 t3_4 (tables1 i) j k r := by
  decide +kernel

theorem loTest_0 : Covers (Cube loTest) ⟨1,2⟩ ⟨0,2⟩ ⟨3,4⟩ :=
  two loTest_ok
    (terminal act1_2 act0_2 act3_4 signs_loTest_0_0)
    (terminal act1_2 act0_2 act3_4 signs_loTest_0_1)

private theorem signs_loTest_1_0 :
    ∀ i j k r, 0 < scale t121_128 t1_2 t4_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_1_1 :
    ∀ i j k r, 0 < scale t121_128 t1_2 t4_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_1 : Covers (Cube loTest) ⟨121,128⟩ ⟨1,2⟩ ⟨4,8⟩ :=
  two loTest_ok
    (terminal act121_128 act1_2 act4_8 signs_loTest_1_0)
    (terminal act121_128 act1_2 act4_8 signs_loTest_1_1)

private theorem signs_loTest_2_0 :
    ∀ i j k r, 0 < scale t61_64 t1_2 t4_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_2_1 :
    ∀ i j k r, 0 < scale t61_64 t1_2 t4_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_2 : Covers (Cube loTest) ⟨61,64⟩ ⟨1,2⟩ ⟨4,8⟩ :=
  two loTest_ok
    (terminal act61_64 act1_2 act4_8 signs_loTest_2_0)
    (terminal act61_64 act1_2 act4_8 signs_loTest_2_1)

end RA18.Fourth.Spin.Blend.T9

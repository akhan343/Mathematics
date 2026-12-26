module
public import SP03.SymPowerChart
public import SP03.SymPowerCost

/-! Verify the common assignment of terms to monomials and the
no-carry bounds for the simultaneous reductions. -/
@[expose] public section
namespace SP03.SymPower.Constants
open SymHidden
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
set_option Elab.async false

theorem quarticRoute_256 : between 0 256 (chart.Q.check) :=
  segment (by decide +kernel)

theorem quarticRoute_512 : between 256 512 (chart.Q.check) :=
  segment (by decide +kernel)

theorem quarticRoute_768 : between 512 768 (chart.Q.check) :=
  segment (by decide +kernel)

theorem quarticRoute_1024 : between 768 1024 (chart.Q.check) :=
  segment (by decide +kernel)

theorem quarticRoute_1280 : between 1024 1280 (chart.Q.check) :=
  segment (by decide +kernel)

theorem quarticRoute_1536 : between 1280 1536 (chart.Q.check) :=
  segment (by decide +kernel)

theorem quarticRoute_1792 : between 1536 1792 (chart.Q.check) :=
  segment (by decide +kernel)

theorem quarticRoute_2048 : between 1792 2048 (chart.Q.check) :=
  segment (by decide +kernel)

theorem quarticRoute_2304 : between 2048 2304 (chart.Q.check) :=
  segment (by decide +kernel)

theorem quarticRoute_2560 : between 2304 2560 (chart.Q.check) :=
  segment (by decide +kernel)

theorem quarticRoute_2816 : between 2560 2816 (chart.Q.check) :=
  segment (by decide +kernel)

theorem quarticRoute_3072 : between 2816 3072 (chart.Q.check) :=
  segment (by decide +kernel)

theorem quarticRoute_3328 : between 3072 3328 (chart.Q.check) :=
  segment (by decide +kernel)

theorem quarticRoute_3584 : between 3328 3584 (chart.Q.check) :=
  segment (by decide +kernel)

theorem quarticRoute_3840 : between 3584 3840 (chart.Q.check) :=
  segment (by decide +kernel)

theorem quarticRoute_4096 : between 3840 4096 (chart.Q.check) :=
  segment (by decide +kernel)

theorem quarticRoute_4352 : between 4096 4352 (chart.Q.check) :=
  segment (by decide +kernel)

theorem quarticRoute_4608 : between 4352 4608 (chart.Q.check) :=
  segment (by decide +kernel)

theorem quarticRoute_4864 : between 4608 4864 (chart.Q.check) :=
  segment (by decide +kernel)

theorem quarticRoute_5120 : between 4864 5120 (chart.Q.check) :=
  segment (by decide +kernel)

theorem quarticRoute_5376 : between 5120 5376 (chart.Q.check) :=
  segment (by decide +kernel)

theorem quarticRoute_5632 : between 5376 5632 (chart.Q.check) :=
  segment (by decide +kernel)

theorem quarticRoute_5888 : between 5632 5888 (chart.Q.check) :=
  segment (by decide +kernel)

theorem quarticRoute_6144 : between 5888 6144 (chart.Q.check) :=
  segment (by decide +kernel)

theorem quarticRoute_6400 : between 6144 6400 (chart.Q.check) :=
  segment (by decide +kernel)

theorem quarticRoute_6656 : between 6400 6656 (chart.Q.check) :=
  segment (by decide +kernel)

theorem quarticRoute_6912 : between 6656 6912 (chart.Q.check) :=
  segment (by decide +kernel)

theorem quarticRoute_7168 : between 6912 7168 (chart.Q.check) :=
  segment (by decide +kernel)

theorem quarticRoute_7280 : between 7168 7280 (chart.Q.check) :=
  segment (by decide +kernel)

theorem quarticRoute_ : between 0 7280 (chart.Q.check) :=
  (SymHidden.join quarticRoute_256 (SymHidden.join quarticRoute_512 (SymHidden.join quarticRoute_768 (SymHidden.join quarticRoute_1024 (SymHidden.join quarticRoute_1280 (SymHidden.join quarticRoute_1536 (SymHidden.join quarticRoute_1792 (SymHidden.join quarticRoute_2048 (SymHidden.join quarticRoute_2304 (SymHidden.join quarticRoute_2560 (SymHidden.join quarticRoute_2816 (SymHidden.join quarticRoute_3072 (SymHidden.join quarticRoute_3328 (SymHidden.join quarticRoute_3584 (SymHidden.join quarticRoute_3840 (SymHidden.join quarticRoute_4096 (SymHidden.join quarticRoute_4352 (SymHidden.join quarticRoute_4608 (SymHidden.join quarticRoute_4864 (SymHidden.join quarticRoute_5120 (SymHidden.join quarticRoute_5376 (SymHidden.join quarticRoute_5632 (SymHidden.join quarticRoute_5888 (SymHidden.join quarticRoute_6144 (SymHidden.join quarticRoute_6400 (SymHidden.join quarticRoute_6656 (SymHidden.join quarticRoute_6912 (SymHidden.join quarticRoute_7168 quarticRoute_7280))))))))))))))))))))))))))))

theorem limits_512 : between 0 512 (budget chart) :=
  segment (by decide +kernel)

theorem limits_1024 : between 512 1024 (budget chart) :=
  segment (by decide +kernel)

theorem limits_1536 : between 1024 1536 (budget chart) :=
  segment (by decide +kernel)

theorem limits_2048 : between 1536 2048 (budget chart) :=
  segment (by decide +kernel)

theorem limits_2560 : between 2048 2560 (budget chart) :=
  segment (by decide +kernel)

theorem limits_3072 : between 2560 3072 (budget chart) :=
  segment (by decide +kernel)

theorem limits_3584 : between 3072 3584 (budget chart) :=
  segment (by decide +kernel)

theorem limits_4096 : between 3584 4096 (budget chart) :=
  segment (by decide +kernel)

theorem limits_4608 : between 4096 4608 (budget chart) :=
  segment (by decide +kernel)

theorem limits_5120 : between 4608 5120 (budget chart) :=
  segment (by decide +kernel)

theorem limits_5632 : between 5120 5632 (budget chart) :=
  segment (by decide +kernel)

theorem limits_6144 : between 5632 6144 (budget chart) :=
  segment (by decide +kernel)

theorem limits_6656 : between 6144 6656 (budget chart) :=
  segment (by decide +kernel)

theorem limits_7168 : between 6656 7168 (budget chart) :=
  segment (by decide +kernel)

theorem limits_7280 : between 7168 7280 (budget chart) :=
  segment (by decide +kernel)

theorem limits_ : between 0 7280 (budget chart) :=
  (SymHidden.join limits_512 (SymHidden.join limits_1024 (SymHidden.join limits_1536 (SymHidden.join limits_2048 (SymHidden.join limits_2560 (SymHidden.join limits_3072 (SymHidden.join limits_3584 (SymHidden.join limits_4096 (SymHidden.join limits_4608 (SymHidden.join limits_5120 (SymHidden.join limits_5632 (SymHidden.join limits_6144 (SymHidden.join limits_6656 (SymHidden.join limits_7168 limits_7280))))))))))))))

theorem quarticPlan : chart.Q.Verified :=
  ⟨by unfold Plan.SameSize; decide +kernel, quarticRoute_⟩

#print axioms quarticPlan
#print axioms limits_
end SP03.SymPower.Constants
end

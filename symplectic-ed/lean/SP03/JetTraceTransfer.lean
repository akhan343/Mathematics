module
public import SP03.JetFrameCubeTerms
public import SP03.JetTraceDefs

/-! Returning from the fourth-order frame deformation to the physical datum. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix JetFrame
set_option maxHeartbeats 3500000

open DiagPole HahnSeries

theorem sweep_fourth (A : ComplexMat 4) : parameter^4 • put A = mono 4 A := by
  ext i j : 1
  change single (1:ℚ) (1:ℂ) ^ 4 * single 0 (A i j) = single 4 (A i j)
  norm_num [pow_succ,single_mul_single]

theorem input_before {L R D : ComplexMat 4} {P T V W Y : JetFrame.M ℂ} {G : JetFrame.M F}
    (e : D*R=L*join P) (f : DiagPole.Frame L R DiagPole.e)
    (b : low 5 (join (G - tSweep P T V W Y))) :
    low 5 (data (DiagPole.put L) (DiagPole.put R) G - (datum D + mono 1 (data L R T) +
      mono 2 (data L R V) + mono 3 (data L R W) + mono 4 (data L R Y))) := by
  have w : data L R P = D := by
    rw [data,← e,Matrix.mul_assoc,back_right f.right,Matrix.mul_one]
  have x := low_data L R b
  rw [data_sub,show tSweep P T V W Y = cubic P T V W + parameter^4 • putM Y from rfl,
    data_add,cubic_data,data_smul,← put_data,sweep_fourth,w] at x
  exact x

#print axioms input_before

end SP03.Series.JetFrame
end

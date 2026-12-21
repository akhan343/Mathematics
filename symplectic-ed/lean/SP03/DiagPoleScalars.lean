module
public import SP03.DiagPoleConstants
public import SP03.PlaneMarkedPole

/-! Reduction of a quadratic perturbation and the polar coordinate. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPole
open Matrix Gauge.Plane.Pole
set_option maxHeartbeats 2500000

theorem out {K : Type} [Field K] {L R : M K} {i : K}
    (f : Frame L R i) (Y : M K) :
    back L * (L*Y*Rᵀ) * (back R)ᵀ = Y := by
  simp only [Matrix.mul_assoc]
  rw [← transpose_mul,back_left f.right,transpose_one,Matrix.mul_one,← Matrix.mul_assoc,
    back_left f.left,Matrix.one_mul]

theorem pole {L R : M ℂ} (f : Frame L R e) (x y : Plan ℂ) :
    ¬ low 0 (put L * x.lift.Y y.lift parameter * (put R)ᵀ) := by
  intro a
  have b : low 0 (back (put L)) := by rw [← put_back]; exact datum_low _
  have c : low 0 (back (put R)) := by rw [← put_back]; exact datum_low _
  have u := (b.right a).right c.tr
  rw [out f.put_frame] at u
  exact unbounded_parameter (u (.inr 0) (.inl 0))

theorem shrinking (B : M ℂ) : parameter • put B = mono 1 B := by
  ext i j : 1
  change HahnSeries.single (1:ℚ) (1:ℂ) * HahnSeries.single 0 (B i j)=_
  rw [HahnSeries.single_mul_single,add_zero,one_mul]
  rfl

theorem shrink2 (B : M ℂ) : parameter^2 • put B = mono 2 B := by
  have z (K : Type) [Field K] (t : K) (A : M K) : t^2 • A = t • t • A := by rw [sq,mul_smul]
  rw [z,shrinking]
  ext i j : 1
  change HahnSeries.single (1:ℚ) (1:ℂ) * HahnSeries.single (1:ℚ) (B i j)=_
  rw [HahnSeries.single_mul_single,one_mul,one_add_one_eq_two]
  rfl

theorem over_quad (D E N : M ℂ) :
    over D (put D + parameter • put E + parameter^2 • put N) := by
  rw [shrinking,shrink2]
  have a := mono_low 1 E
  have b := mono_low 2 N
  refine ⟨((datum_low D).add (a.mono (by norm_num))).add (b.mono (by norm_num)),?_⟩
  change part 0 (datum D + mono 1 E + mono 2 N)=D
  rw [part_add,part_add,part_data,low_iff.mp a 0 (by norm_num),low_iff.mp b 0 (by norm_num),
    add_zero,add_zero]

end SP03.Series.DiagPole
end

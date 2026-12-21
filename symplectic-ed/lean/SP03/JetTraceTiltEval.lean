module
public import SP03.JetTraceTiltJet
public import SP03.JetTraceNormalize

/-! Evaluation of the regular tilt along a Hahn arc. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3600000

namespace TriB
variable {X : B F} {A U V : B ℂ}
theorem half (x : TriB X A U V) : TriB (halfNeg X) (halfNeg A) (halfNeg U) (halfNeg V) := by
  have h := x.neg.scale (Tri.const (2:ℂ)⁻¹)
  simp only [map_inv₀,map_ofNat,zero_smul,zero_add,add_zero] at h
  exact h

theorem zero : TriB 0 0 0 0 := by simpa only [map_zero] using const 0

theorem one : TriB 1 1 0 0 := by simpa only [map_one] using const 1

theorem pre_k (x : TriB X A U V) : TriB (k*X) (k*A) (k*U) (k*V) := by
  simpa only [Matrix.zero_mul,zero_add] using blade.mul x

theorem add_one (x : TriB X A U V) : TriB (X+1) (A+1) U V := by
  simpa only [add_zero] using x.add one

theorem one_sub (x : TriB X A U V) : TriB (1-X) (1-A) (-U) (-V) := by
  simpa only [zero_sub] using one.sub x

theorem sub_step (x : TriB X A U V) {Y : B F} {D H I : B ℂ} (y : TriB Y D H I) :
    TriB (X-parameter • Y) A (U-D) (V-H) := by
  simpa only [sub_zero] using x.sub y.step
theorem add_step (x : TriB X A U V) {Y : B F} {D H I : B ℂ} (y : TriB Y D H I) :
    TriB (X+parameter • Y) A (U+D) (V+H) := by
  simpa only [add_zero] using x.add y.step

theorem of_diff (x : Diff A X U) (e : readTwo X=V) : TriB X A U V :=
  fun i j => ⟨x.over i j,x.fixed_entry i j,x.coeff i j,congrArg (fun Y : B ℂ => Y i j) e⟩
end TriB

theorem tilt_tri {P T V : M ℂ} {D : M F} {S z a S₁ z₁ a₁ S₂ z₂ a₂ : B ℂ}
    {X Y Z : B F} (p : TriM D P T V) (x : TriB X S S₁ S₂) (y : TriB Y z z₁ z₂)
    (g : TriB Z a a₁ a₂) :
    TriM (normTilt D X Y Z parameter) (normTilt P S z 0 0)
      (slopeTilt P T S z a S₁ z₁) (accelTilt P T V S z a S₁ z₁ a₁ S₂ z₂) := by
  have o := (((p 2 2).add ((p 1 1).sub (y.mul g)).tr).add (x.mul (p 1 2))).half
  have u := (p 0 1).pre_k.neg
  have b := (p 0 2).pre_k.neg
  have c := (p 0 3).pre_k.neg
  have h := x.mul y
  have l := (((p 2 3).add_one.add (x.mul (p 1 3))).step.sub (h.add h)).tr
  have q := (((p 1 3).step.sub (y.add y)).sub (y.mul ((p 2 3).add (x.mul (p 1 3))))).tr
  intro i j
  fin_cases i <;> fin_cases j
  · exact TriB.zero
  · exact TriB.zero
  · exact TriB.zero
  · exact TriB.zero
  · simpa [normTilt,slopeTilt,accelTilt] using (y.mul u.tr).neg.sub_step b.tr
  · exact TriB.zero
  · exact TriB.zero
  · exact TriB.zero
  · have t := ((h.sub_step TriB.one).mul u.tr).add_step (x.mul b.tr)
    simpa [normTilt,slopeTilt,accelTilt] using t
  · simpa [normTilt,slopeTilt,accelTilt,regO] using (o.mul u).step.neg
  · simpa [normTilt,slopeTilt,accelTilt,regO] using (o.mul b).step.neg
  · simpa [normTilt,slopeTilt,accelTilt,regO] using (o.mul c).step.neg
  · exact TriB.zero
  · have t := ((o.tr.mul (p 1 1)).one_sub.step.add l).pre_k
    simpa [normTilt,slopeTilt,accelTilt,regO] using t
  · have t := (q.sub_step (o.tr.mul (p 1 2))).pre_k
    simpa [normTilt,slopeTilt,accelTilt,regO] using t
  exact TriB.zero

end SP03.Series.JetFrame
end

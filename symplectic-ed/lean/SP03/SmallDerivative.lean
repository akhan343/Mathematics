module
public import SP03.SmallSystem

/-! Nonsingularity of the regularized system in both extreme components. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Matrix Pencil

variable {m : ℕ} {U Y H L : ComplexMat m} {e : ℂ}

def diff (U Y : ComplexMat m) : Module.End ℂ (ComplexMat m) where
  toFun H := (sharp H * Y + sharp Y * H) +
    boost (bracket H (rot Y) + bracket Y (rot H)) + even (bracket H U)
  map_add' H K := by
    simp only [bracket,even,boost,sharp_add,rot_add,Matrix.add_mul,Matrix.mul_add,rot_sub]
    abel
  map_smul' t H := by
    simp only [bracket,even,boost,sharp_smul,rot_smul,Matrix.mul_smul,Matrix.smul_mul,
      smul_sub,smul_add,rot_sub]
    rfl

theorem height_iff (r : rot Y = e • Y) : leadingEq U Y = 0 ↔ height (proj e U) Y := by
  rw [leading_iff,r,br_smul,br_self,smul_zero,eq_self,true_and]
  have k : even (bracket Y U) = bracket Y (proj e U) := by
    rw [even,rot_bracket,r,br_scale,proj,br_add,br_smul]
  rw [k,bracket,sub_eq_zero,height]

theorem diff_iff : diff U Y H = 0 ↔ sharp H * Y + sharp Y * H = 0 ∧
    bracket H (rot Y) + bracket Y (rot H) = 0 ∧ even (bracket H U) = 0 := by
  change sharp H * Y + sharp Y * H + boost (bracket H (rot Y) + bracket Y (rot H)) +
    even (bracket H U) = 0 ↔ _
  apply decompose_boost
  · rw [sharp_add,sharp_mul,sharp_mul,sharp_sharp,sharp_sharp,add_comm]
  · rw [sharp_add,adj_bracket,adj_bracket]; abel
  · exact adj_bracket _ _
  rw [rot_add,rot_bracket,rot_bracket,rot_rot,rot_rot,br_opp Y,br_opp H]; abel

theorem tangent_rot (s : e*e=1) (y : Sp Y) (r : rot Y=e • Y)
    (a : sharp (Y * L) * Y + sharp Y * (Y * L) = 0)
    (b : bracket (Y * L) (rot Y) + bracket Y (rot (Y * L)) = 0) :
    sharp L + L = 0 ∧ rot (Y * L) = e • (Y * L) := by
  have l := sharp_sp.mp y
  rw [sharp_mul,Matrix.mul_assoc,l,Matrix.mul_one,← Matrix.mul_assoc,l,one_mul] at a
  refine ⟨a,?_⟩
  have j : sharp L = -L := eq_neg_of_add_eq_zero_left a
  rw [rot_mul,r,Matrix.smul_mul,br_smul,br_smul,← smul_add] at b
  have n : e ≠ 0 := left_ne_zero_of_mul (s.trans_ne one_ne_zero)
  have c := (smul_eq_zero.mp b).resolve_left n
  have d (N : ComplexMat m) : bracket Y (Y*N)=N-sharp N := by
    rw [bracket,sharp_mul,← Matrix.mul_assoc,l,one_mul,Matrix.mul_assoc,l,Matrix.mul_one]
  rw [br_opp Y,d,d,← rot_adj,j,rot_neg] at c
  have z : rot L=L := sub_eq_zero.mp (double_zero (by
    rw [show rot L-L+(rot L-L) = -(L- -L)+(rot L- -rot L) by abel,c]))
  rw [rot_mul,r,z,Matrix.smul_mul]

theorem regular (s : e*e=1) (p : Split (proj e U))
    (h : height (proj e U) Y) : Function.Bijective (diff U Y) := by
  have r := hrot s p (proj_rot s _) h
  suffices i : Function.Injective (diff U Y) from ⟨i,LinearMap.injective_iff_surjective.mp i⟩
  ·
    apply (injective_iff_map_eq_zero _).mpr
    intro H k
    let L := sharp Y * H
    have f : Y*L=H := by
      rw [show L=sharp Y*H from rfl,← Matrix.mul_assoc,mul_eq_one_comm.mp (sharp_sp.mp h.1),one_mul]
    rw [← f,diff_iff] at k
    obtain ⟨j,t⟩ := tangent_rot s h.1 r k.1 k.2.1
    have a := k.2.2
    rw [even,rot_bracket,t,br_scale,← br_smul,← br_add,bracket,sub_eq_zero] at a
    have b := regular_height p h j a
    rw [← f,b,Matrix.mul_zero]

end SP03.Series.Small
end

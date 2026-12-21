module
public import SP03.SmallCount
public import SP03.RayPencil
public import SP03.SymplecticFrames

/-! At the two extreme algebraic levels the critical value determines the
component. In particular no unbounded branch contributes there. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Matrix Ray

variable {m : ℕ} {X : Mat m F} {U Z M : ComplexMat m} {e : ℂ}

def extreme (m : ℕ) (e : ℂ) := e * (2 * (m:ℂ))

theorem extreme_trace (s : e*e=1) (k : M*M=1) :
    M.trace = extreme m e ↔ M = e • (1 : ComplexMat m) := by
  have c : trace (1 : ComplexMat m) = 2*(m:ℂ) := by
    simp [trace_one,Idx]; ring
  refine ⟨fun h => ?_,by intro h; rw [h,trace_smul,c,extreme,smul_eq_mul]⟩
  let P := (2:ℂ)⁻¹ • (1 - e • M)
  have p : P*P=P := by
    have u : (1-e • M)*(1-e • M)=(1-e • M)+(1-e • M) := by
      rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_smul,
        Matrix.smul_mul,smul_smul,s,k,one_smul]
      abel
    rw [show P=_ from rfl,Matrix.smul_mul,Matrix.mul_smul,u,← two_smul ℂ,
      inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  have z : trace P=0 := by
    rw [show P=_ from rfl,trace_smul,trace_sub,trace_smul,c,h,extreme,
      smul_eq_mul,smul_eq_mul,← mul_assoc e e,s,one_mul,sub_self,mul_zero]
  rw [trace_projection P p,Nat.cast_eq_zero,rank_zero_iff] at z
  have a := (smul_eq_zero.mp z).resolve_left (by norm_num : (2:ℂ)⁻¹ ≠ 0)
  rw [sub_eq_zero] at a
  rw [a,smul_smul,s,one_smul]

theorem gram_involution (y : Sp Z) (h : bracket (flipJ Z) (rot (flipJ Z))=0) :
    Zᵀ*Z=sharp Z*rot Z ∧ (Zᵀ*Z)*(Zᵀ*Z)=1 := by
  have t : flipJ Z = -rot Z := by rw [rot,neg_neg]
  rw [t,rot_neg,rot_rot,bracket,sub_eq_zero] at h
  have j (W : ComplexMat m) : sharp (-W) = -sharp W := by simp [sharp]
  rw [j,j,neg_mul,mul_neg,neg_neg,neg_mul,mul_neg,neg_neg] at h
  have r : sharp (rot Z) = Zᵀ := by rw [rot,j,sharp_flip,neg_neg]
  have v : Zᵀ*Z = sharp Z*rot Z := by rw [← r,h]
  refine ⟨v,?_⟩
  nth_rw 1 [v]
  rw [← r,Matrix.mul_assoc,← Matrix.mul_assoc (rot Z),← rot_adj,← rot_mul,
    mul_eq_one_comm.mp (sharp_sp.mp y),rot_one,one_mul,sharp_sp.mp y]

theorem residue_system (c : critical (scale (datum U)) X) (x : low 0 X) :
    Sp (part 0 X) ∧ leadingEq U (flipJ (part 0 X))=0 := by
  have y : over (flipJ (part 0 X)) (flipJ X) := ⟨x.flip,part_flip x⟩
  have k := (residue (U:=U) y).2
  have a : problem U (flipJ X)=0 := by
    rw [problem,equation_iff nonzero,flip_flip]; exact c
  rw [a,part_zero] at k
  have z := sp_flip (leading_iff.mp k.symm).1
  rw [flip_flip] at z
  exact ⟨z,k.symm⟩

theorem bounded_price (U : ComplexMat m) (x : low 0 X) :
    (value (scale (datum U)) X).coeff 0 = ((part 0 X)ᵀ * (part 0 X)).trace := by
  have h := x.sub (datum_low U).scaled
  rw [value,pairing,trace_part,right_part h.tr h,part_transpose,part_sub,
    (datum_low U).drops,sub_zero]

theorem extreme_iff (s : e*e=1) (a : AlgebraicIndependent ℚ (flat U))
    (c : critical (scale (datum U)) X) :
    (value (scale (datum U)) X).coeff 0 = extreme m e ↔
      low 0 X ∧ rot (part 0 X)=e • part 0 X := by
  have b : low 0 X ↔ IsAlgebraic ℚ ((value (scale (datum U)) X).coeff 0) := by
    have g : low 1 (scale (datum U)) := by rw [scale,shrinking_data]; exact mono_low _ _
    exact bounded_iff c g (by norm_num) (by rwa [scale,shrinking_data,part_mono])
  have k : IsAlgebraic ℚ (extreme m e) := by
    rw [constant_iff]
    intro d
    have t : d 2=0 := by rw [show (2:ℂ)=1+1 by norm_num,map_add]; simp
    rcases sq_eq_one_iff.mp (show e^2=1 by rw [pow_two,s]) with rfl|rfl <;>
      simp [extreme,Derivation.leibniz,t]
  by_cases x : low 0 X
  · obtain ⟨y,t⟩ := residue_system c x
    have j := gram_involution y (leading_iff.mp t).2.1
    have u : IsUnit (sharp (part 0 X)) := isUnit_of_mul_isUnit_left
      (show IsUnit (sharp (part 0 X) * part 0 X) by rw [sharp_sp.mp y]; exact isUnit_one)
    rw [bounded_price _ x,extreme_trace s j.2,j.1,and_iff_right x]
    exact ⟨fun h => u.mul_left_cancel (by rw [Matrix.mul_smul,sharp_sp.mp y,h]),
      fun h => by rw [h,Matrix.mul_smul,sharp_sp.mp y]⟩
  have f : (value (scale (datum U)) X).coeff 0 ≠ extreme m e :=
    fun h => x (b.mpr (h.symm ▸ k))
  simp [x,f]

end SP03.Series.Small
end

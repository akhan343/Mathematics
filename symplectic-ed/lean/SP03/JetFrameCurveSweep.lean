module
public import SP03.JetFrameCurveSolve

/-! A second-order perturbation in all nine free blocks. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3600000

namespace Plan.Fixed
variable {w : Plan F}
theorem middle (a : Plan.Fixed w) : FixedM w.middle := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero
  · exact a.Z
  · exact FixedB.one
  · exact FixedB.zero
  · exact a.O
  · exact (a.S.mul a.Z).sub FixedB.one
  · exact a.S
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero

theorem quadratic (a : Plan.Fixed w) : FixedM w.quadratic := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.k.mul ((a.O.tr.mul ((a.Z.mul a.U.tr).add a.B₀.tr)).add a.C.tr)
  · exact FixedB.zero
  · exact FixedB.zero
  · exact FixedB.zero


end Plan.Fixed

def arc (P T T₂ : M ℂ) := swept P T + parameter^2 • putM T₂

theorem arc_shape {P T T₂ : M ℂ} (s : Shape P) (h : FreeBlocks T) (v : FreeBlocks T₂) :
    Shape (arc P T T₂) := by
  constructor
  · intro i
    change swept P T i 0 + parameter^2 • putB (T₂ i 0) = _
    rw [(swept_shape s h).col,v.col,map_zero,smul_zero,add_zero]
  intro i
  change swept P T 3 i + parameter^2 • putB (T₂ 3 i) = _
  rw [(swept_shape s h).row,v.row,map_zero,smul_zero,add_zero]

theorem arc_diff (P T T₂ : M ℂ) : DiffM P (arc P T T₂) T := by
  have over : OverM P (arc P T T₂) := by
    rw [over_join,arc,swept,join_add,join_add,join_smul,join_smul,
      ← put_join,← put_join,← put_join]
    exact DiagPole.over_quad _ _ _
  intro i j
  refine ⟨over i j,?_,?_⟩
  · exact ((FixedB.put (P i j)).add ((FixedB.put (T i j)).scale turn_s)).add
      ((FixedB.put (T₂ i j)).scale (by rw [map_pow,turn_s]))
  ext a b
  change (DiagPole.cst (P i j a b) + parameter * DiagPole.cst (T i j a b)
    + parameter^2 * DiagPole.cst (T₂ i j a b)).coeff 1 = _
  simp [sq,parameter,DiagPole.cst,HahnSeries.C,HahnSeries.single_mul_single]

theorem arc_data (L R : ComplexMat 4) (P T T₂ : M ℂ) :
    data (DiagPole.put L) (DiagPole.put R) (arc P T T₂) =
      datum (data L R P) + mono 1 (data L R T) + mono 2 (data L R T₂) := by
  rw [arc,data_add,data_swept,data_smul,← put_data,DiagPole.shrink2]

theorem diff_data {D T : M ℂ} {Y : M F} (L R : ComplexMat 4) (h : DiffM D Y T) :
    DiagPhase.Jet (data (DiagPole.put L) (DiagPole.put R) Y)
      (data L R D) (data L R T) := by
  have a := ((DiagPhase.Jet.const L).mul h.jet).mul (DiagPhase.Jet.const (DiagPole.back R))
  simp only [Matrix.zero_mul,zero_add,Matrix.mul_zero,add_zero] at a
  rw [data,← DiagPole.put_back]
  exact a

theorem steady_data {D : M ℂ} {Y : M F} (L R : ComplexMat 4) (h : OverM D Y) (t : FixedM Y) :
    low 1 (data (DiagPole.put L) (DiagPole.put R) Y - datum (data L R D)) := by
  have a := low_one_of_turn (over_join.mp h) (fixed_join t)
  rw [data,← DiagPole.put_back,data,DiagPhase.put_mul,DiagPhase.put_mul]
  change low 1 (datum L * join Y * datum (DiagPole.back R) - _)
  rw [← Matrix.sub_mul,← Matrix.mul_sub]
  exact ((datum_low L).left a).right (datum_low _)

theorem steady_basis {D : M ℂ} {Y : M F} (L R : ComplexMat 4) (h : OverM D Y) (t : FixedM Y) :
    low 1 (basis (DiagPole.put L) (DiagPole.put R) Y - datum (basis L R D)) := by
  have a := low_one_of_turn (over_join.mp h) (fixed_join t)
  rw [basis,← DiagPole.put_tr,basis,DiagPhase.put_mul,DiagPhase.put_mul]
  change low 1 (datum L * join Y * datum Rᵀ - _)
  rw [← Matrix.sub_mul,← Matrix.mul_sub]
  exact ((datum_low L).left a).right (datum_low _)

end SP03.Series.JetFrame
end

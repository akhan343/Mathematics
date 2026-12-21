module
public import SP03.JetFramePair

/-! Extension of the noncommuting block construction to the Hahn field. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3500000

abbrev putB := DiagPole.cst.mapMatrix (m:=Fin 2)
abbrev putM := putB.mapMatrix (m:=Fin 4)

theorem put_tr (A : B ℂ) : putB Aᵀ = (putB A)ᵀ := rfl
theorem put_k : putB k = k := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [putB,k]

theorem put_join (D : M ℂ) : DiagPole.put (join D) = join (putM D) := rfl
theorem put_data (L R : ComplexMat 4) (A : M ℂ) :
    DiagPole.put (data L R A) = data (DiagPole.put L) (DiagPole.put R) (putM A) := by
  rw [data,map_mul,map_mul,put_join,DiagPole.put_back]
  rfl

theorem put_basis (L R : ComplexMat 4) (A : M ℂ) :
    DiagPole.put (basis L R A) = basis (DiagPole.put L) (DiagPole.put R) (putM A) := by
  rw [basis,map_mul,map_mul,put_join,DiagPole.put_tr]
  rfl

namespace Plan
variable (p : Plan ℂ)
def lift : Plan F :=
  ⟨putB p.U,putB p.B₀,putB p.C,putB p.A,putB p.N,putB p.P,putB p.H,
    putB p.Q,putB p.O,putB p.S,putB p.Z⟩

theorem lift_valid (v : p.Valid) : p.lift.Valid := by
  rw [Valid]
  simp only [lift,← put_tr,v.1,v.2.1,v.2.2.1,v.2.2.2,map_neg,and_self]

theorem put_finite : putM p.finite = p.lift.finite := by
  ext i j : 1
  change putB (p.finite i j)=_
  fin_cases i <;> fin_cases j <;> simp [finite,lift,put_k,put_tr,-RingHom.mapMatrix_apply]

theorem put_linear : putM p.linear = p.lift.linear := by
  ext i j : 1
  change putB (p.linear i j)=_
  fin_cases i <;> fin_cases j <;> simp [linear,lift,put_k,put_tr,-RingHom.mapMatrix_apply]

theorem put_quadratic : putM p.quadratic = p.lift.quadratic := by
  ext i j : 1
  change putB (p.quadratic i j)=_
  fin_cases i <;> fin_cases j <;> simp [quadratic,lift,put_k,put_tr,-RingHom.mapMatrix_apply]

theorem put_middle : putM p.middle = p.lift.middle := by
  ext i j : 1
  change putB (p.middle i j)=_
  fin_cases i <;> fin_cases j <;> simp [middle,lift,-RingHom.mapMatrix_apply]

theorem put_last : putM p.last = p.lift.last := by
  ext i j : 1
  change putB (p.last i j)=_
  fin_cases i <;> fin_cases j <;> simp [last,lift,put_k,put_tr,-RingHom.mapMatrix_apply]
end Plan
end SP03.Series.JetFrame
end

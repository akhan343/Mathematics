module
public import SP03.PlaneLocal

/-! A regular four-variable change of frame near a normalized decomposition with separated spectrum. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


open Filter Topology
variable {m : ℕ} {U X Y : ComplexMat m} {A B E F : Frame m ℂ} {x : State m ℂ}


def move (q : Pair ℂ) : Sq 2 ℂ := !![1+q 0,q 2;q 3,1+q 1]
@[simp] theorem move_zero : move 0=1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [move]

def normRows (a b : Frame m ℂ) : Pair ℂ :=
  ![(aᵀ*a) 0 0-1,(aᵀ*a) 1 1-1,(aᵀ*a) 0 1,(bᵀ*b) 0 1]
def retune (F : Frame m ℂ) (Y : ComplexMat m) (q : Pair ℂ) : Pair ℂ :=
  let a := Y*F*move q
  normRows a (Yᵀ*a)

variable {d : Fin 2 → ℂ}

theorem tuned {a b : Frame m ℂ} (h : normRows a b=0) :
    aᵀ*a=1 ∧ bᵀ*b=diagonal (bᵀ*b).diag := by
  have aa : (aᵀ*a) 0 0=1 := sub_eq_zero.mp (congrFun h 0)
  have ab : (aᵀ*a) 1 1=1 := sub_eq_zero.mp (congrFun h 1)
  have ac : (aᵀ*a) 0 1=0 := congrFun h 2
  have bc : (bᵀ*b) 0 1=0 := congrFun h 3
  have c (v : Frame m ℂ) : (vᵀ*v) 1 0=(vᵀ*v) 0 1 := congrArg (fun M => M 0 1)
    (show (vᵀ*v)ᵀ=vᵀ*v by rw [transpose_mul,transpose_transpose])
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [aa,ab,ac,bc,c]

theorem retune_eq (h : Slice.Normal X A B d) (p : X*F=A) (q : Pair ℂ) :
    retune F X q =
    ![(1+q 0)^2+(q 3)^2-1,(q 2)^2+(1+q 1)^2-1,
      (1+q 0)*q 2+q 3*(1+q 1),(1+q 0)*d 0*q 2+q 3*d 1*(1+q 1)] := by
  have z : Xᵀ*A=B := by
    rw [h.prod,transpose_mul,transpose_transpose,Matrix.mul_assoc,h.norm,Matrix.mul_one]
  have t (C : Frame m ℂ) : (C * move q)ᵀ*(C*move q)=(move q)ᵀ*(Cᵀ*C)*move q := by
    rw [transpose_mul]; simp only [Matrix.mul_assoc]
  simp only [retune,p,← Matrix.mul_assoc Xᵀ,z,normRows,t,h.norm,h.gram,Matrix.mul_one]
  funext i; fin_cases i <;>
    simp [Matrix.mul_apply,move,Fin.sum_univ_two,diagonal_apply] <;> ring

theorem retune_zero (h : Slice.Normal X A B d) (p : X*F=A) : retune F X 0=0 := by
  rw [retune_eq h p]
  funext i; fin_cases i <;> simp

theorem retune_regular (h : Slice.Normal X A B d) (p : X*F=A) :
    RegularAt (retune F X) 0 := by
  have k : d 0-d 1≠0 := sub_ne_zero.mpr (h.sep.ne (by decide))
  intro y
  let o := (y 3 - d 1*y 2)/(d 0-d 1)
  let z : Pair ℂ := ![y 0/2,y 1/2,o,y 2-o]
  let s : Pair ℂ := ![z 0^2+z 3^2,z 2^2+z 1^2,z 0*z 2+z 3*z 1,
    z 0*d 0*z 2+z 3*d 1*z 1]
  have a : d 0*z 2+z 3*d 1=y 3 := by
    simp [z,o]; field_simp; ring
  have b (t : ℂ) : retune F X (0+t • z)=0+t • y+t^2 • s := by
    rw [retune_eq h p,zero_add,zero_add]
    funext i; fin_cases i
    · simp [s,z]; ring
    · simp [s,z]; ring
    · simp [s,z]; ring
    · simp [s]; linear_combination t * a
  refine ⟨z,?_⟩
  simp_rw [b]
  simpa using! (line_deriv (0:Pair ℂ) y).add (((hasDerivAt_id' (0:ℂ)).pow 2).smul_const s)

set_option maxHeartbeats 1200000 in
theorem retune_smooth (F : Frame m ℂ) :
    ContDiff ℂ 1 (fun p : Coords m × Pair ℂ => retune F (matrixOf p.1) p.2) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [retune,normRows,Matrix.mul_apply,matrixOf,move,
    Fin.sum_univ_two] <;> fun_prop

end SP03.Series.Gauge.Plane
end


module
public import SP03.JetFrameSolve

/-! Interleaving the four 2-column blocks gives the frame conventions
used by the diagonal-pole formalization. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 4200000
variable {K : Type} [Field K]
def place : Idx 4 → Fin 4 := Sum.elim id id
def lane : Idx 4 → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)

def join (A : M K) : Mat 4 K :=
  of fun i j => A (place i) (place j) (lane i) (lane j)

omit [Field K] in
theorem join_tr (A : M K) : join (tr A) = (join A)ᵀ := rfl
theorem join_add (A B : M K) : join (A+B) = join A + join B := rfl
theorem join_neg (A : M K) : join (-A) = -join A := rfl
theorem join_smul (t : K) (A : M K) : join (t • A) = t • join A := rfl

theorem join_mul (A B : M K) : join (A*B) = join A * join B := by
  ext i j
  simp [join,Matrix.mul_apply,Matrix.sum_apply,Idx,Fintype.sum_sum_type,Fin.sum_univ_succ,place,lane]
  abel

theorem join_j : join (j : M K) = DiagPole.J K := by
  ext i l
  rcases i with i|i <;> rcases l with l|l <;> fin_cases i <;> fin_cases l <;>
    simp [join,j,place,lane,DiagPole.J,DiagPole.double,DiagPole.form]

theorem join_g : join (g : M K) = DiagPole.G K := by
  ext i l
  rcases i with i|i <;> rcases l with l|l <;> fin_cases i <;> fin_cases l <;>
    simp [join,g,place,lane,DiagPole.G,DiagPole.double,DiagPole.gram]

theorem join_h (e : K) : e • join h = DiagPole.H e := by
  ext i l
  rcases i with i|i <;> rcases l with l|l <;> fin_cases i <;> fin_cases l <;>
    simp [join,h,place,lane,DiagPole.H,DiagPole.double,DiagPole.h]

theorem join_lead : join (Plan.lead : M K) = DiagPole.lead K := by
  ext i l
  rcases i with i|i <;> rcases l with l|l <;> fin_cases i <;> fin_cases l <;>
    simp [join,k,Plan.lead,place,lane,DiagPole.lead,DiagPole.unit11]

end SP03.Series.JetFrame
end

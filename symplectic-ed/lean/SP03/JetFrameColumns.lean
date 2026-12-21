module
public import SP03.JetFrameRealize

/-! Column frames and two-by-two coordinate blocks. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 2800000

abbrev Tall := Matrix (Fin 4) (Fin 2) ℂ
abbrev Pair := Matrix (Idx 4) (Fin 2) ℂ
abbrev Four := Matrix (Fin 4) (Fin 4) ℂ
abbrev Cols := Fin 4 → Pair

def stack (L : Cols) : ComplexMat 4 :=
  of fun i j => L (place j) i (lane j)

def pieces (L R : Cols) : M ℂ := of fun i j => (L i)ᵀ * R j
def gram (L R : Cols) : M ℂ := pieces L (fun i => std 4 ℂ * R i)

theorem stack_mul (A : ComplexMat 4) (R : Cols) :
    A * stack R = stack (fun i => A * R i) := by
  ext i j
  simp [stack,Matrix.mul_apply]

theorem stack_pieces (L R : Cols) :
    (stack L)ᵀ * stack R = join (pieces L R) := by
  ext i j
  simp [stack,join,pieces,Matrix.mul_apply]

theorem stack_gram (L R : Cols) :
    (stack L)ᵀ * std 4 ℂ * stack R = join (gram L R) := by
  rw [Matrix.mul_assoc,stack_mul,stack_pieces]
  rfl

theorem stack_H (L : Cols) (e : ℂ) (a : ∀ i,
    std 4 ℂ * L i = ![e,e,-e,-e] i • L i) :
    std 4 ℂ * stack L = stack L * DiagPole.H e := by
  have t : DiagPole.H e = diagonal fun i => ![e,e,-e,-e] (place i) := by
    rw [DiagPole.H,DiagPole.double,DiagPole.h,fromBlocks_diagonal]
    congr 1
    funext i
    cases i <;> rfl
  rw [stack_mul,t]
  ext i j
  simp [stack,a,mul_comm]

theorem build_frame {L R : Cols} {e : ℂ}
    (u : gram L L=j) (v : gram R R=j) (w : pieces R R=g)
    (a : ∀ i, std 4 ℂ * L i = ![e,e,-e,-e] i • L i) :
    DiagPole.Frame (stack L) (stack R) e :=
  ⟨by rw [stack_gram,u,join_j],by rw [stack_gram,v,join_j],
    by rw [stack_pieces,w,join_g],stack_H L e a⟩

def coords (L R : Cols) (U : ComplexMat 4) : M ℂ :=
  -j * gram L (fun i => U * R i)

theorem coords_eq {L R : Cols} {e : ℂ} (f : DiagPole.Frame (stack L) (stack R) e)
    (U : ComplexMat 4) : U * stack R = stack L * join (coords L R U) := by
  rw [coords,join_mul,join_neg,join_j,← stack_gram,← stack_mul]
  have a := DiagPole.back_right f.left
  simp only [DiagPole.back,Matrix.mul_assoc] at a
  rw [← Matrix.mul_assoc _ _ (U * stack R),← Matrix.mul_assoc _ _ (U * stack R),
    a,Matrix.one_mul]

theorem coords_shape {L R : Cols} {U : ComplexMat 4}
    (u : gram L L=j) (v : gram R R=j)
    (c : U*R 0 = -(L 1 + L 1))
    (r : (L 0)ᵀ * std 4 ℂ * U = (R 0)ᵀ * std 4 ℂ) :
    Shape (coords L R U) := by
  have a (i : Fin 4) : gram L (fun k => U * R k) i 0 = -(j i 1 + j i 1) := by
    change (L i)ᵀ * (std 4 ℂ * (U * R 0)) = _
    rw [c,Matrix.mul_neg,Matrix.mul_add,Matrix.mul_neg,Matrix.mul_add,← u]
    rfl
  have b (i : Fin 4) : gram L (fun k => U * R k) 0 i = j 0 i := by
    change (L 0)ᵀ * (std 4 ℂ * (U * R i)) = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,r,Matrix.mul_assoc,← v]
    rfl
  constructor
  · intro i
    rw [coords,Matrix.mul_apply]
    simp only [a]
    fin_cases i <;> simp [j,Fin.sum_univ_succ]
  intro i
  rw [coords,Matrix.mul_apply]
  simp [j,Fin.sum_univ_succ,b]

theorem coords_center (L R : Cols) (U : ComplexMat 4) :
    coords L R U 1 1 = -((L 2)ᵀ * std 4 ℂ * U * R 1) := by
  rw [coords,Matrix.mul_apply]
  simp [j,Fin.sum_univ_succ,gram,pieces,Matrix.mul_assoc]

theorem stack_lead (L R : Cols) :
    stack L * DiagPole.lead ℂ * (stack R)ᵀ = L 0 * k * (R 0)ᵀ := by
  ext i l
  simp [stack,DiagPole.lead,DiagPole.unit11,k,Matrix.mul_apply,Idx,Fintype.sum_sum_type,
    Fin.sum_univ_succ,lane,place,Function.swap]

end SP03.Series.JetFrame
end

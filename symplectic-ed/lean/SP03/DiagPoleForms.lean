module
public import SP03.ThreeSpecialization

/-! Two four-dimensional frames for an escaping normal pair. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPole
open Matrix Gauge.Plane.Pole
set_option maxHeartbeats 2500000

abbrev Bl (K : Type) := Matrix (Fin 4) (Fin 4) K
abbrev I := Idx 4
abbrev M (K : Type) := Mat 4 K

variable {K : Type} [Field K]
def double (x y : Bl K) : M K := fromBlocks x 0 0 y

def j : Bl K := !![0,0,1,0;0,0,0,1;-1,0,0,0;0,-1,0,0]
def form : Bl K := !![0,0,0,1;0,0,1,0;0,-1,0,0;-1,0,0,0]
def gram : Bl K := !![0,0,-1,0;0,0,0,1;-1,0,0,0;0,1,0,0]
def h (e : K) : Bl K := diagonal ![e,e,-e,-e]

abbrev J (K : Type) [Field K] := double (form (K:=K)) form
abbrev G (K : Type) [Field K] := double (gram (K:=K)) gram
abbrev H (e : K) := double (h e) (h e)

theorem dbl_mul (a b c d : Bl K) : double a b * double c d = double (a*c) (b*d) := by
  simp [double,fromBlocks_multiply]
theorem dbl_tr (a b : Bl K) : (double a b)ᵀ=double aᵀ bᵀ := by simp [double,fromBlocks_transpose]
theorem dbl_one : double (1 : Bl K) 1 = 1 := fromBlocks_one
theorem dbl_neg (a b : Bl K) : double (-a) (-b) = -double a b := by simp [double,fromBlocks_neg]

theorem J_sq : J K * J K = -1 := by
  have e : (form : Bl K)*form = -1 := by
    ext i k; fin_cases i <;> fin_cases k <;>
      simp [form,Matrix.mul_apply,Fin.sum_univ_succ]
  rw [J,dbl_mul,e,dbl_neg,dbl_one]

theorem G_sq : G K * G K = 1 := by
  have e : (gram : Bl K)*gram = 1 := by
    ext i k; fin_cases i <;> fin_cases k <;>
      simp [gram,Matrix.mul_apply,Fin.sum_univ_succ]
  rw [G,dbl_mul,e,dbl_one]

def re : I → I :=
  Sum.elim (![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1])
    (![Sum.inl 2, Sum.inl 3, Sum.inr 2, Sum.inr 3])

def order : I ≃ I := ⟨re,re,by decide +kernel,by decide +kernel⟩
def switch (K : Type) [Field K] : M K := (1 : M K).submatrix id order

theorem switched (D : M K) :
    (switch K)ᵀ * D * switch K = D.submatrix order order := by
  ext i k
  simp only [switch,Matrix.mul_apply,transpose_apply,submatrix_apply,id_eq,Matrix.one_apply,
    ite_mul,mul_ite,zero_mul,mul_zero,one_mul,mul_one,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

theorem local_std : (switch K)ᵀ * std 4 K * switch K = double j j := by
  rw [switched,std_blocks]
  ext i k
  rcases i with i|i <;> rcases k with k|k <;> fin_cases i <;> fin_cases k <;>
    simp [double,order,re,j]

end SP03.Series.DiagPole
end

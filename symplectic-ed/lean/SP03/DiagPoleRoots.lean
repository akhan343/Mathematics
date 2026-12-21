module
public import SP03.DiagPoleRealize

/-! Square-root choices adapted to the W₄₁ = 0 section of the boundary conics. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPole
open Matrix Gauge.Plane.Pole
set_option maxHeartbeats 2500000

open AlgBridge
variable {d : I → ℂ} {t g : ℂ}

def root (d : I → ℂ) (i : Fin 4) := (minus d i)⁻¹ * (scaleRoot d i)⁻¹

theorem root_ok (v : AlgebraicIndependent ℚ d) (i : Fin 4) :
    (minus d i ^ 2 - plus d i ^ 2) * root d i ^ 2=1 := by
  have n : minus d i ≠ 0 := (Gauge.Plane.distinct_data v).1 _
  have a : (minus d i ^ 2 - plus d i ^ 2) = minus d i ^ 2 * scaleRoot d i ^ 2 := by
    rw [scaleRoot_sq,mass,ratio]
    field_simp
  rw [a,root,mul_pow,inv_pow,inv_pow,mul_mul_mul_comm,
    mul_inv_cancel₀ (pow_ne_zero _ n), mul_inv_cancel₀ (pow_ne_zero _ (scaleRoot_ne v i)),one_mul]

def partner (v : AlgebraicIndependent ℚ d) (i k : Fin 4) (l : i≠k)
    {α β : ℂ} (a : α^2=1) (b : β^2= -1) : Pair where
  a := plus d i
  c := plus d k
  b := minus d i
  d := minus d k
  n := α * root d i
  m := β * root d k
  n2 := by rw [mul_pow,a,one_mul,root_ok v]
  m2 := by rw [mul_pow,b,neg_one_mul,mul_neg,root_ok v]
  cross := by
    obtain ⟨p,h₁,h₂,h₃,h₄⟩ := pair_exists v i k l
    simpa only [h₁,h₂,h₃,h₄,plus,minus] using p.cross
  trace := by
    obtain ⟨p,h₁,h₂,h₃,h₄⟩ := pair_exists v i k l
    simpa only [h₁,h₂,h₃,h₄,plus,minus] using p.trace

def leftPair (v : AlgebraicIndependent ℚ d) (a : t^2=1) (b : g^2= -1) :=
  partner v 0 3 (by decide) (show (1 : ℂ)^2=1 by simp)
    (show (t*g)^2= -1 by rw [mul_pow,a,b,one_mul])

def rightPair (v : AlgebraicIndependent ℚ d) (b : g^2= -1) :=
  partner v 1 2 (by decide) (show (-1 : ℂ)^2=1 by norm_num)
    (show (-g)^2= -1 by rw [neg_sq,b])

def route : I → I :=
  Sum.elim ![.inl 0, .inl 3, .inr 0, .inr 3] ![.inl 1, .inl 2, .inr 1, .inr 2]
def undo : I → I :=
  Sum.elim ![.inl 0, .inr 0, .inr 1, .inl 1] ![.inl 2, .inr 2, .inr 3, .inl 3]
def mark : I ≃ I := ⟨route,undo,by decide +kernel,by decide +kernel⟩
def shuffle := (1 : M ℂ).submatrix id mark

theorem shuffled (D : M ℂ) : shuffleᵀ * D * shuffle = D.submatrix mark mark := by
  ext i k
  simp only [shuffle,Matrix.mul_apply,transpose_apply,submatrix_apply,id_eq,Matrix.one_apply,
    ite_mul,mul_ite,zero_mul,mul_zero,one_mul,mul_one,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

theorem shuffle_orth : shuffleᵀ * shuffle = 1 := by
  have b := shuffled 1
  rw [Matrix.mul_one] at b
  rw [b]
  ext i k
  simp [Matrix.one_apply]

theorem shuffle_std : shuffleᵀ * std 4 ℂ * shuffle = double j j := by
  rw [shuffled,std_blocks]
  ext i k
  rcases i with i|i <;> rcases k with k|k <;> fin_cases i <;> fin_cases k <;>
    simp [double,mark,route,j]

theorem shuffle_diag (v : AlgebraicIndependent ℚ d) (a : t^2=1) (b : g^2= -1) :
    shuffleᵀ * diagonal d * shuffle = double (leftPair v a b).D (rightPair v b).D := by
  rw [shuffled]
  have k : (diagonal d).submatrix mark mark=diagonal (d ∘ mark) := by
    ext i k
    simp [diagonal_apply]
  rw [k]
  ext i j
  by_cases h : i=j
  · subst j
    rcases i with i|i <;> fin_cases i <;>
      simp [mark,route,double,Pair.D,leftPair,rightPair,partner,plus,minus]
  rcases i with i|i <;> rcases j with j|j <;> simp [double,Pair.D,diagonal_apply] at h ⊢ <;> simp [h]

end SP03.Series.DiagPole
end

module
public import SP03.DiagPoleRealize

/-! Noncommuting two-by-two blocks for a Laurent normal pair.
We work in the order of the four frame columns, each of width two.
The skew multiplier is scaled by the eigenvalue, so all formulae in
these coordinates have integer coefficients. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3000000
abbrev B (K : Type) := Matrix (Fin 2) (Fin 2) K
abbrev M (K : Type) := Matrix (Fin 4) (Fin 4) (B K)
variable {K : Type} [Field K]

def k : B K := !![0,-1;1,0]
def j : M K := !![0,0,0,1;0,0,1,0;0,-1,0,0;-1,0,0,0]
def g : M K := !![0,0,-1,0;0,0,0,1;-1,0,0,0;0,1,0,0]
def h : M K := !![1,0,0,0;0,1,0,0;0,0,-1,0;0,0,0,-1]

def tr (A : M K) : M K := of fun i j => (A j i)ᵀ

theorem k_tr : (k : B K)ᵀ = -k := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [k]

theorem k_square : (k : B K) * k = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [k,Matrix.mul_apply,Fin.sum_univ_succ]

theorem k_left (A : B K) : k * (k * A) = -A := by
  rw [← Matrix.mul_assoc,k_square,neg_one_mul]

structure Plan (K : Type) where
  U : B K
  B₀ : B K
  C : B K
  A : B K
  N : B K
  P : B K
  H : B K
  Q : B K
  O : B K
  S : B K
  Z : B K

namespace Plan

variable (p : Plan K)
def Valid := p.Sᵀ = p.S ∧ p.Zᵀ = p.Z ∧ p.Aᵀ = -p.A ∧ p.Hᵀ = -p.H

def Y (t : K) : M K :=
  !![t⁻¹ • k,0,0,0;
     0,p.Z,1,0;
     p.O,p.S*p.Z-1,p.S,0;
     0,t • (k*p.Oᵀ*p.Z),t • (k*p.Oᵀ),t • k]

def R (t : K) : M K :=
  !![0,t • p.U,1+t • p.B₀,t • p.C;
     -(t • p.Uᵀ),p.A,-p.N,p.P;
     -1-t • p.B₀ᵀ,p.Nᵀ,p.H,p.Q;
     -(t • p.Cᵀ),-p.Pᵀ,-p.Qᵀ,t⁻¹ • k]

def lead : M K := !![k,0,0,0;0,0,0,0;0,0,0,0;0,0,0,0]

def middle : M K :=
  !![0,0,0,0;0,p.Z,1,0;p.O,p.S*p.Z-1,p.S,0;0,0,0,0]

def last : M K :=
  !![0,0,0,0;0,0,0,0;0,0,0,0;0,k*p.Oᵀ*p.Z,k*p.Oᵀ,k]

theorem expansion (t : K) :
    p.Y t = t⁻¹ • lead + p.middle + t • p.last := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [Y,lead,middle,last]

theorem skew (a : p.Valid) (t : K) : tr (p.R t) = -p.R t := by
  obtain ⟨_,_,A,H⟩ := a
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [tr,R,A,H,k_tr,sub_eq_add_neg] <;> exact add_comm _ _

theorem symplectic (a : p.Valid) {t : K} (n : t ≠ 0) :
    tr (p.Y t) * j * p.Y t = j := by
  obtain ⟨S,Z,_,_⟩ := a
  ext i l : 1
  simp only [Matrix.mul_apply]
  fin_cases i <;> fin_cases l <;>
    simp [tr,Y,j,Fin.sum_univ_succ,S,Z,k_tr,
      Matrix.mul_assoc,k_left,k_square,smul_smul,inv_mul_cancel₀ n,mul_inv_cancel₀ n] <;>
    noncomm_ring

end Plan
end SP03.Series.JetFrame
end

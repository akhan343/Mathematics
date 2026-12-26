module
public import SP03.OrbitRing

/-! Linear syzygies of the leading equations. The two matrix identities
and the two orientations of the orbit identity account for 160 of the
161 rows in code/sym_syz.py. The trace-word calculation and modular
rank calculations are separate. -/
@[expose] public section
noncomputable section
namespace SP03.SymSyz
open Matrix Series.Gauge.Plane.Pole.Compress
set_option maxHeartbeats 3000000

variable {m : ℕ} {R : Type} [CommRing R]

def S (X : Mat m R) := Xᵀ * J₀ m R * X
def H (X : Mat m R) := X * Xᵀ
def F (X : Mat m R) := H X + J₀ m R * H X * J₀ m R
def C (A : Mat m R) := A - J₀ m R * A * J₀ m R

theorem first (X : Mat m R) : X * J₀ m R * S X - S Xᵀ * J₀ m R * X = 0 := by
  simp only [S,transpose_transpose,Matrix.mul_assoc,sub_self]

theorem second (X : Mat m R) :
    F X * X - J₀ m R * X * S X - X * F Xᵀ + S Xᵀ * X * J₀ m R = 0 := by
  simp only [F,H,S,transpose_transpose,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  abel

theorem C_comm (A : Mat m R) : J₀ m R * C A = C A * J₀ m R := by
  rw [C,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,jsq,
    Matrix.mul_assoc (J₀ m R * A),jsq]
  simp [add_comm]

theorem C_transpose (A : Mat m R) : (C A)ᵀ = C Aᵀ := by
  simp only [C,transpose_sub,transpose_mul,jtr,Matrix.mul_neg,Matrix.neg_mul,
    neg_neg,Matrix.mul_assoc]

def L (X K : Mat m R) := K * C (H X) + C (H X) * K
def B (X K : Mat m R) := -(C (Xᵀ * K * X) + C (Xᵀ * K * X))

theorem left_ok (X K : Mat m R) (k : Kᵀ = -K) (j : J₀ m R * K = K * J₀ m R) :
    (L X K)ᵀ = -L X K ∧ J₀ m R * L X K = L X K * J₀ m R := by
  constructor
  · simp only [L,transpose_add,transpose_mul,k,C_transpose,H,transpose_transpose,
      Matrix.mul_neg,Matrix.neg_mul]
    abel
  · rw [L,Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc,j,Matrix.mul_assoc,
      C_comm,← Matrix.mul_assoc,← Matrix.mul_assoc (J₀ m R),C_comm,
      Matrix.mul_assoc (C (H X)),j,← Matrix.mul_assoc (C (H X))]

theorem right_ok (X K : Mat m R) (k : Kᵀ = -K) :
    (B X K)ᵀ = -B X K ∧ J₀ m R * B X K = B X K * J₀ m R := by
  constructor
  · simp only [B,transpose_neg,transpose_add,C_transpose,transpose_mul,transpose_transpose,
      k,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
    simp only [C,Matrix.mul_neg,Matrix.neg_mul]
    abel
  · simp only [B,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_add,Matrix.add_mul,C_comm]

def relation (X K : Mat m R) :=
  (K * F X - F X * K) * X -
    (K * J₀ m R * X * S X + K * J₀ m R * X * S X) +
    (S Xᵀ * K * X * J₀ m R + S Xᵀ * K * X * J₀ m R)

theorem expansion (X K : Mat m R) : L X K * X + X * B X K = relation X K := by
  simp only [L,B,C,F,H,S,relation,transpose_transpose,Matrix.add_mul,Matrix.mul_add,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_neg,Matrix.mul_assoc]
  abel

def orbit (X U : Mat m R) := ∀ K : Mat m R, Kᵀ = -K → J₀ m R*K = K*J₀ m R →
  (Uᵀ * (K*X)).trace = 0 ∧ (Uᵀ * (X*K)).trace = 0

theorem third (X U K : Mat m R) (k : Kᵀ = -K) (j : J₀ m R * K = K * J₀ m R)
    (a : orbit X U) : (Uᵀ * relation X K).trace = 0 := by
  obtain ⟨s,t⟩ := left_ok X K k j
  obtain ⟨v,w⟩ := right_ok X K k
  rw [← expansion,Matrix.mul_add,trace_add,(a _ s t).1,(a _ v w).2,zero_add]

#print axioms first
#print axioms second
#print axioms third
end SP03.SymSyz

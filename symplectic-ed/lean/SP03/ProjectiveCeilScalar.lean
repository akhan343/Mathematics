module
public import SP03.PolarTest

/-! A small certificate for the chart tests in the diagonal degeneration.
Write the two block columns of W as L and R. If JL = LU, R = LV, and the
anticommutator of U and V is a nonzero scalar, the polar kernel vanishes.
The only inversion required is a left inverse of the first block of L. -/
@[expose] public section
noncomputable section
namespace SP03.Series.ProjectiveCeil
open Matrix Gauge.Plane.Pole Polar.Chart
set_option maxHeartbeats 600000

variable {m : ℕ} {K : Type} [Field K]
abbrev Sq (m : ℕ) (K : Type) := Matrix (Fin m) (Fin m) K
variable {A B C D P U V S : Sq m K} {d e : K}

structure Action (A B C D P U V : Sq m K) (d : K) : Prop where
  pivot : P * A = 1
  top : A * U = C
  bottom : C * U = -A
  first : A * V = B
  second : C * V = D
  mixed : U * V + V * U = d • (1 : Sq m K)
  nonzero : d ≠ 0

private theorem scalar_zero {H G : Mat m K} (two : (2 : K) ≠ 0)
    (n : d ≠ 0) (s : Hᵀ = H) (t : Gᵀ = G)
    (h : std m K * G + G * std m K = d • H) : H = 0 := by
  have u := congrArg Matrix.transpose h
  rw [transpose_add,transpose_mul,transpose_mul,t,std_transpose,Matrix.mul_neg,
    Matrix.neg_mul,← neg_add,add_comm,transpose_smul,s,h] at u
  apply (smul_eq_zero.mp (show d • H = 0 from ?_)).resolve_left n
  ext i j
  exact Compress.halve (isUnit_iff_ne_zero.mpr two)
    (congrArg (fun M => M i j) (neg_eq_iff_add_eq_zero.mp u))

theorem Action.clean (a : Action A B C D P U V d) (two : (2 : K) ≠ 0) :
    Clean (fromBlocks A B C D) := by
  refine ⟨det_ne_zero_of_left_inverse a.pivot, ?_⟩
  intro Z k
  let L := fromRows A C
  let R := fromRows B D
  let T := Z.toRows₁
  have z : Z = fromRows T 0 := by
    have s := k.support
    rw [← fromRows_toRows Z,Polar.Chart.top,fromBlocks_mul_fromRows] at s
    simp only [Matrix.one_mul,Matrix.zero_mul,add_zero] at s
    exact (fromRows_toRows Z).symm.trans s.symm
  have inj {E F : Matrix (Fin m) (Idx m) K} (h : L * E = L * F) : E = F := by
    unfold L at h
    rw [fromRows_mul,fromRows_mul] at h
    have u := congrArg (fun Y : Matrix (Fin m) (Idx m) K => P * Y) (fromRows_inj h).1
    rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,a.pivot,Matrix.one_mul,Matrix.one_mul] at u
  have j : std m K * L = L * U := by
    simp only [L,std_blocks,fromBlocks_mul_fromRows,fromRows_mul,Matrix.zero_mul,
      Matrix.one_mul,Matrix.neg_mul,zero_add,add_zero,a.top,a.bottom]
  have r : L * V = R := by unfold L R; rw [fromRows_mul,a.first,a.second]
  have x : fromBlocks A B C D * Z = L * T := by
    rw [z,fromBlocks_mul_fromRows]
    simp only [L,fromRows_mul,Matrix.mul_zero,add_zero]
  have y : fromBlocks A B C D * std m K * Z = -(R * T) := by
    rw [z,Matrix.mul_assoc,std_blocks,fromBlocks_mul_fromRows,fromBlocks_mul_fromRows]
    simp only [R,fromRows_mul,Matrix.mul_zero,Matrix.neg_mul,Matrix.zero_mul,Matrix.one_mul,
      Matrix.mul_neg,zero_add,add_zero]
    ext (i|i) j <;> rfl
  have l := k.symm
  rw [x] at l
  have h : (fromBlocks A B C D * std m K * Z)ᵀ = fromBlocks A B C D * std m K * Z :=
    k.intertwine
  rw [y,transpose_neg,neg_inj] at h
  have c : fromBlocks A B C D * Z * std m K = std m K * (fromBlocks A B C D * Z) :=
    k.commute
  have f : T * std m K = U * T := by
    rw [x,← Matrix.mul_assoc (std m K),j,Matrix.mul_assoc,Matrix.mul_assoc] at c
    exact inj c
  have zero : L * T = 0 := by
    apply scalar_zero two a.nonzero l h
    calc
      _ = L * (U * V + V * U) * T := by
        rw [← r,Matrix.mul_add,Matrix.add_mul]
        rw [← Matrix.mul_assoc (std m K),← Matrix.mul_assoc (std m K),j]
        simp only [Matrix.mul_assoc,f]
      _ = _ := by rw [a.mixed,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]
  have tz : T = 0 := inj (by rw [zero,Matrix.mul_zero])
  rw [z,tz,fromRows_zero]

def twist (S X : Sq m K) := S * X * S

theorem Action.conjugate (a : Action A B C D P U V d) (s : S * S = 1) (t : e * e = 1) :
    Action (twist S A) (e • twist S B) (e • twist S C) (twist S D)
      (twist S P) (e • twist S U) (e • twist S V) d := by
  have mul (X Y : Sq m K) : twist S X * twist S Y = twist S (X * Y) := by
    have h (Z : Sq m K) : S * (S * Z) = Z := by rw [← Matrix.mul_assoc,s,Matrix.one_mul]
    simp only [twist,Matrix.mul_assoc,h]
  have one : twist S 1 = 1 := by rw [twist,Matrix.mul_one,s]
  constructor
  · rw [mul,a.pivot,one]
  · rw [Matrix.mul_smul,mul,a.top]
  · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,t,one_smul,mul,a.bottom,
      twist,Matrix.mul_neg,Matrix.neg_mul]; rfl
  · rw [Matrix.mul_smul,mul,a.first]
  · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,t,one_smul,mul,a.second]
  · simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,t,one_smul,mul]
    rw [twist,twist,← Matrix.add_mul,← Matrix.mul_add,a.mixed,
      Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,s]
  · exact a.nonzero

#print axioms Action.clean
end SP03.Series.ProjectiveCeil
end

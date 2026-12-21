module
public import SP03.SmallLift

/-! Extra equations for the other components of the stationary locus at zero. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Matrix
variable {m : ℕ} {K : Type} [Field K] {X Y B M : Mat m K}

def cm (A B : Mat m K) := A * B - B * A
def wall (A : Mat m K) := sharp A * rot A + sharp (rot A) * A
def middle (A : Mat m K) := sharp A * rot A
def base (A : Mat m K) := bracket A (rot A)
def four (A : Mat m K) := boost (boost A)
def eight (A : Mat m K) := boost (four A)
def partK (M B : Mat m K) := odd B + M * odd B * M
def fixup (M A B : Mat m K) := eight (even B) + cm M (cm (wall A) (odd B))
def raw (t : K) (V A : Mat m K) := base A + t • bracket A V
def complete (t : K) (V M A : Mat m K) :=
  gramErr A + (raw t V A + fixup M A (bracket A V))

structure Reflect (M : Mat m K) : Prop where
  adj : sharp M=M
  stable : rot M=M
  sq : M*M=1

structure Stationary (V A : Mat m K) : Prop where
  sp : Sp A
  zero : base A = 0
  left : even (bracket A V) = 0
  right : cm (wall A) (odd (bracket A V)) = 0

@[simp] theorem adj_neg (A : Mat m K) : sharp (-A) = -sharp A := by simp [sharp]
@[simp] theorem adj_wall (A : Mat m K) : sharp (wall A) = wall A := by
  simp only [wall,sharp_add,sharp_mul,sharp_sharp,add_comm]
@[simp] theorem rot_wall (A : Mat m K) : rot (wall A)=wall A := by
  rw [wall,rot_add,rot_mul,rot_mul,rot_adj,rot_adj,rot_rot,add_comm]
@[simp] theorem adj_cm (A B : Mat m K) : sharp (cm A B) = -cm (sharp A) (sharp B) := by
  simp [cm]
@[simp] theorem rot_cm (A B : Mat m K) : rot (cm A B) = cm (rot A) (rot B) := by
  rw [cm,rot_sub,rot_mul,rot_mul,cm]
theorem cm_neg (A B : Mat m K) : cm A (-B) = -cm A B := by
  rw [cm,cm,mul_neg,neg_mul]; abel
theorem cm_add (A B C : Mat m K) : cm A (B+C) = cm A B + cm A C := by
  simp only [cm,Matrix.mul_add,Matrix.add_mul]; abel
theorem cm_smul (A B : Mat m K) (t : K) : cm A (t • B) = t • cm A B := by
  simp [cm,smul_sub]
theorem cm_zero (A : Mat m K) : cm A 0 = 0 := by simp [cm]
theorem cm_anti (r : Reflect M) (B : Mat m K) : M * cm M B * M = -cm M B := by
  rw [cm,Matrix.mul_sub,← Matrix.mul_assoc,r.sq,one_mul,Matrix.sub_mul,Matrix.mul_assoc,
    Matrix.mul_assoc,r.sq,Matrix.mul_one]; abel

theorem reflected {V : Mat m K} (h : Stationary V X) : Reflect (middle X) := by
  have b := sub_eq_zero.mp h.zero
  change sharp X * rot X = sharp (rot X) * X at b
  constructor
  · rw [middle,sharp_mul,sharp_sharp,← b]
  · rw [middle,rot_mul,rot_adj,rot_rot,← b]
  · unfold middle
    nth_rw 2 [b]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (rot X),← rot_adj,← rot_mul,
      mul_eq_one_comm.mp (sharp_sp.mp h.sp),rot_one,one_mul,sharp_sp.mp h.sp]

theorem wall_at {V : Mat m K} (h : Stationary V X) : wall X = boost (middle X) := by
  rw [wall,boost,middle,← show sharp X*rot X=sharp (rot X)*X from sub_eq_zero.mp h.zero]

theorem wall_commutes (x : Sp X) : cm (wall X) (base X)=0 := by
  let A := sharp X * rot X
  let B := sharp (rot X) * X
  have a : A * B = 1 := by
    dsimp [A,B]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (rot X),← rot_adj,← rot_mul,
      mul_eq_one_comm.mp (sharp_sp.mp x),rot_one,one_mul,sharp_sp.mp x]
  have b := mul_eq_one_comm.mp a
  change (A+B)*(A-B)-(A-B)*(A+B)=0
  simp only [Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,a,b]; abel

theorem rot_base (A : Mat m K) : rot (base A) = -base A := by
  rw [base,rot_bracket,rot_rot,br_opp A]

theorem cm_base (x : Sp X) : cm (wall X) (odd (base X))=0 := by
  rw [odd,rot_base,sub_neg_eq_add,cm_add,wall_commutes x,zero_add]

theorem four_eq (A : Mat m K) : four A = (4:K) • A := by
  rw [show (4:K)=2+2 by norm_num,add_smul,two_smul]; rfl
theorem eight_eq (A : Mat m K) : eight A = (8:K) • A := by
  rw [eight,boost,four_eq,← add_smul,show (4:K)+4=8 by norm_num]

end SP03.Series.Small
end

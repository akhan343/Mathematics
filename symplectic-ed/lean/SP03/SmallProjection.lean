module
public import SP03.SmallWall

/-! The complementary projections at a stationary point. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Matrix
variable {m : ℕ} {K : Type} [Field K] {X V M B : Mat m K}

theorem odd_neg (B : Mat m K) : rot (odd B) = -odd B := by
  rw [odd,rot_sub,rot_rot,neg_sub]

theorem adj_odd (B : Mat m K) : sharp (odd B) = odd (sharp B) := by
  rw [odd,sharp_sub,← rot_adj,odd]

theorem adj_fixup (r : Reflect M) (x : Mat m K) (b : sharp B = -B) :
    sharp (fixup M x B) = -fixup M x B := by
  rw [fixup,eight_eq,sharp_add,sharp_smul,adj_cm,adj_cm,r.adj,adj_wall,adj_odd,b,
    show odd (-B) = -odd B by rw [odd,odd,rot_neg]; abel,cm_neg,neg_neg,cm_neg,cm_neg,
    show sharp (even B) = -even B by rw [even,sharp_add,← rot_adj,b,rot_neg]; abel,
    smul_neg]
  abel

theorem fixup_image (r : Reflect M) (X B : Mat m K) : partK M (fixup M X B) = 0 := by
  let C := cm M (cm (wall X) (odd B))
  have c : rot C = -C := by
    rw [show C=_ from rfl,rot_cm,rot_cm,r.stable,rot_wall,odd_neg,cm_neg,cm_neg]
  have y : odd (fixup M X B) = C+C := by
    change eight (even B)+C-rot (eight (even B)+C)=_
    rw [eight_eq,rot_add,c,rot_smul,show rot (even B)=even B by
      rw [even,rot_add,rot_rot,add_comm]]
    abel
  rw [partK,y,Matrix.mul_add,Matrix.add_mul,show M*C*M= -C from cm_anti r _]; abel

theorem cm_sq (r : Reflect M) (B : Mat m K) : cm M (cm M B)= (B-M*B*M)+(B-M*B*M) := by
  rw [cm,cm,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,r.sq,one_mul,
    Matrix.mul_assoc B M M,r.sq,Matrix.mul_one,← Matrix.mul_assoc]
  abel

theorem partition (h : Stationary V X) (B : Mat m K) :
    fixup (middle X) X B + four (partK (middle X) B) = (16:K) • B := by
  have a (A C D : Mat m K) : cm (A+C) D=cm A D+cm C D := by
    simp only [cm,Matrix.add_mul,Matrix.mul_add]; abel
  rw [fixup,wall_at h,boost,a,cm_add,cm_sq (reflected h),
    show (16:K)=(8:K)+8 by norm_num,add_smul,← eight_eq]
  unfold partK odd even eight four boost
  abel

theorem partK_properties (r : Reflect M) (b : sharp B= -B) :
    sharp (partK M B)= -partK M B ∧ rot (partK M B)= -partK M B ∧
    M * partK M B = partK M B * M := by
  constructor
  · rw [partK,sharp_add,sharp_mul,sharp_mul,r.adj,adj_odd,b,
      show odd (-B) = -odd B by rw [odd,odd,rot_neg]; abel,
      neg_mul,mul_neg,← Matrix.mul_assoc]
    abel
  constructor
  · rw [partK,rot_add,rot_mul,rot_mul,r.stable,odd_neg,mul_neg,neg_mul]; abel
  rw [partK,Matrix.mul_add,← Matrix.mul_assoc M,← Matrix.mul_assoc M,r.sq,
    one_mul,Matrix.add_mul,Matrix.mul_assoc (M*odd B),r.sq,Matrix.mul_one,add_comm]

theorem fixup_scale (t : K) (M X B : Mat m K) : fixup M X (t • B) = t • fixup M X B := by
  rw [fixup,fixup,even,odd,even,odd,rot_smul,← smul_add,← smul_sub,cm_smul,cm_smul,
    eight_eq,eight_eq,smul_comm (8:K) t,← smul_add]

theorem fixup_add (M X B C : Mat m K) :
    fixup M X (B+C)=fixup M X B+fixup M X C := by
  have x : even (B+C)=even B+even C := by simp only [even,rot_add]; abel
  have y : odd (B+C)=odd B+odd C := by simp only [odd,rot_add]; abel
  rw [fixup,fixup,fixup,x,y,cm_add,cm_add,eight_eq,eight_eq,eight_eq,smul_add]; abel

theorem fixup_raw (s : Sp X) (t : K) (M V : Mat m K) :
    fixup M X (raw t V X) = t • fixup M X (bracket X V) := by
  have u : fixup M X (base X) = 0 := by
    rw [fixup,cm_base s,cm_zero,eight_eq,even,rot_base,add_neg_cancel,smul_zero,zero_add]
  rw [raw,fixup_add,u,zero_add,fixup_scale]

end SP03.Series.Small
end

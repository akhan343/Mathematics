module
public import SP03.SmallRoot

/-! A square system regularizing the height equations at zero data.
The equation is written in the variable Y = J X J. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Matrix
variable {m : ℕ} {K : Type} [Field K] {A B C Y V H : Mat m K}

def bracket (A B : Mat m K) := sharp A * B - sharp B * A

@[simp] theorem adj_bracket (A B : Mat m K) : sharp (bracket A B) = -bracket A B := by
  simp [bracket]
@[simp] theorem rot_bracket (A B : Mat m K) : rot (bracket A B) = bracket (rot A) (rot B) := by
  simp [bracket]
theorem br_opp (A B : Mat m K) : bracket B A = -bracket A B := by
  simp [bracket]
theorem br_self (A : Mat m K) : bracket A A = 0 := by simp [bracket]
theorem br_add (A B C : Mat m K) : bracket A (B+C) = bracket A B + bracket A C := by
  simp only [bracket,sharp_add,Matrix.mul_add,Matrix.add_mul]; abel
theorem br_smul (A B : Mat m K) (t : K) : bracket A (t • B) = t • bracket A B := by
  simp [bracket,smul_sub]
theorem br_scale (A B : Mat m K) (t : K) : bracket (t • A) B = t • bracket A B := by
  simp [bracket,smul_sub]

def even (A : Mat m K) := A + rot A
def odd (A : Mat m K) := A - rot A
def boost (A : Mat m K) := A+A
def gramErr (Y : Mat m K) := sharp Y * Y - 1
def leadingEq (V Y : Mat m K) :=
  gramErr Y + boost (bracket Y (rot Y)) + even (bracket Y V)
def eqn (t : K) (V Y : Mat m K) := leadingEq V Y + t • odd (bracket Y V)

variable [CharZero K]

theorem double_zero (h : A+A=0) : A=0 := by
  ext i j
  exact add_self_eq_zero.mp (congrArg (fun X => X i j) h)

theorem decompose (a : sharp A=A) (b : sharp B= -B) (c : sharp C= -C)
    (r : rot B = -B) : A + B + even C = 0 ↔ A=0 ∧ B=0 ∧ even C=0 := by
  refine ⟨fun h => ?_,by rintro ⟨x,y,z⟩; rw [x,y,z]; simp⟩
  have k := congrArg sharp h
  have t : sharp (even C) = -even C := by
    rw [even,sharp_add,← rot_adj,c,rot_neg]; abel
  rw [sharp_add,sharp_add,a,b,t,sharp_zero] at k
  have u : A=0 := double_zero (by
    rw [show A+A=(A+B+even C)+(A+ -B+ -even C) by abel,h,k,zero_add])
  rw [u,zero_add] at h
  have j := congrArg rot h
  rw [rot_add,r,show rot (even C)=even C by rw [even,rot_add,rot_rot,add_comm],rot_zero] at j
  have v : B=0 := double_zero (by
    rw [show B+B=(B+even C)-(-B+even C) by abel,h,j,sub_self])
  exact ⟨u,v,by rwa [v,zero_add] at h⟩

theorem decompose_boost (a : sharp A=A) (b : sharp B= -B) (c : sharp C= -C)
    (r : rot B = -B) : A + boost B + even C = 0 ↔ A=0 ∧ B=0 ∧ even C=0 := by
  have k : boost B=0 ↔ B=0 := ⟨double_zero,fun e => by rw [boost,e,zero_add]⟩
  rw [decompose a (by rw [boost,sharp_add,b]; abel) c (by rw [boost,rot_add,r]; abel),k]

theorem leading_iff : leadingEq V Y = 0 ↔ Sp Y ∧ bracket Y (rot Y)=0 ∧
    even (bracket Y V)=0 := by
  rw [leadingEq,decompose_boost (by simp [gramErr]) (adj_bracket _ _) (adj_bracket _ _)
    (by rw [rot_bracket,rot_rot,br_opp Y]),gramErr,sub_eq_zero,sharp_sp]

theorem equation_iff {t : K} (n : t ≠ 0) :
    eqn t V Y = 0 ↔ critical (t • V) (flipJ Y) := by
  have h : eqn t V Y = gramErr Y + boost (bracket Y (t • V + rot Y))
      + even (bracket Y V) - t • even (bracket Y V) := by
    simp only [eqn,leadingEq,boost,br_add,br_smul,even,odd,smul_sub,smul_add]; abel
  have k : eqn t V Y = 0 ↔ Sp Y ∧ bracket Y (t • V + rot Y) = 0 := by
    constructor
    · intro z
      let B := bracket Y (rot Y)
      let C := bracket Y V
      let D := boost B + t • odd C
      have e : gramErr Y + D + even C = 0 := by
        simp only [eqn,leadingEq] at z
        unfold D B C
        exact (show _ = leadingEq V Y + t • odd (bracket Y V) by unfold leadingEq; abel).trans z
      have d : sharp D = -D := by
        simp only [D,B,C,boost,odd,sharp_add,sharp_smul,sharp_sub,← rot_adj,adj_bracket,
          rot_neg,smul_sub,smul_neg]; abel
      have r : rot D = -D := by
        have i : rot B = -B := by rw [show B = _ from rfl,rot_bracket,rot_rot,br_opp Y]
        simp only [D,boost,odd,rot_add,i,rot_smul,rot_sub,rot_rot,smul_sub]; abel
      obtain ⟨u,_,f⟩ := (decompose (by simp [gramErr]) d (adj_bracket _ _) r).mp e
      rw [h,u,zero_add,show even (bracket Y V) = 0 from f,add_zero,smul_zero,sub_zero] at z
      exact ⟨sharp_sp.mpr (sub_eq_zero.mp u),double_zero z⟩
    rintro ⟨sp,b⟩
    have a := congrArg rot b
    rw [br_add,br_smul] at a b
    rw [rot_add,rot_smul,rot_bracket Y (rot Y),rot_rot,br_opp Y,rot_zero] at a
    have w : even (bracket Y V) = 0 := by
      apply smul_right_injective _ n
      change t • even (bracket Y V) = t • (0 : Mat m K)
      rw [even,smul_add,smul_zero,eq_neg_of_add_eq_zero_left b,eq_neg_of_add_eq_zero_left a]; abel
    rw [h,br_add,br_smul,b,gramErr,sharp_sp.mp sp,sub_self,w,boost]; simp
  rw [k]
  constructor
  · rintro ⟨s,b⟩
    change linearCrit (t • V - flipJ Y) (flipJ Y)
    apply linear_of_self (s:=(1:K)) one_ne_zero s
    rw [one_smul,sub_eq_add_neg]
    exact sub_eq_zero.mp b
  intro c
  have a := sp_flip c.1
  rw [flip_flip] at a
  have v := linear_forward (show linearCrit (t • V - flipJ Y) (flipJ Y) from c) 1
  rw [one_smul,flip_flip,sub_eq_add_neg] at v
  exact ⟨a,sub_eq_zero.mpr v⟩

end SP03.Series.Small
end

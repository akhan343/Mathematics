module
public import SP03.PlaneSystem

/-! Linearity, the exact second-order formula and regularity. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix
variable {m : ℕ} {R S : Type} [CommRing R] [CommRing S]


variable (E : Frame m R) (U : Mat m R) (x y : State m R)

theorem bal_add (A B C : Frame m R) :
    bal (A+B) C = bal A C + bal B C ∧ bal A (B+C) = bal A B + bal A C := by
  constructor <;> funext i <;> fin_cases i <;>
    simp only [bal,transpose_add,Matrix.add_mul,Matrix.mul_add] <;> rfl
theorem bal_smul (A B : Frame m R) (t : R) :
    bal (t • A) B = t • bal A B ∧ bal A (t • B) = t • bal A B := by
  constructor <;> funext i <;> fin_cases i <;>
    simp only [bal,transpose_smul,Matrix.smul_mul,Matrix.mul_smul] <;> rfl

theorem part_add (A B : Frame m R) (p q : Pair R) :
    part (A+B) p=part A p+part B p ∧ part A (p+q)=part A p+part A q := by
  have t : anti (p+q)=anti p+anti q := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [anti,add_comm]
  have g : symm (p+q)=symm p+symm q := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  simp only [part,t,g,Matrix.mul_add,Matrix.add_mul]
  constructor <;> abel
theorem part_smul (A : Frame m R) (p : Pair R) (t : R) :
    part (t • A) p=t • part A p ∧ part A (t • p)=t • part A p := by
  have b : anti (t • p)=t • anti p := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [anti]
  have g : symm (t • p)=t • symm p := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  simp only [part,b,g,Matrix.mul_smul,Matrix.smul_mul,smul_add,and_self]
theorem take_add (p q : Pair R) : take3 (p+q)=take3 p+take3 q := by
  funext i; fin_cases i <;> simp [take3]
theorem take_smul (p : Pair R) (t : R) : take3 (t • p)=t • take3 p := by
  funext i; fin_cases i <;> simp [take3]

theorem put_add (p q r s : Pair R) (A B C D : Frame m R) :
    put p q A B + put r s C D = put (p+r) (q+s) (A+C) (B+D) := by
  funext i; rcases i with (_|_)|(_|_) <;> rfl
theorem put_smul (p q : Pair R) (A B : Frame m R) (t : R) :
    t • put p q A B = put (t • p) (t • q) (t • A) (t • B) := by
  funext i; rcases i with (_|_)|(_|_) <;> rfl

theorem a_add : fstA (x+y)=fstA x+fstA y := rfl
theorem b_add : sndB (x+y)=sndB x+sndB y := rfl
theorem l_add : left (x+y)=left x+left y := rfl
theorem r_add : right (x+y)=right x+right y := rfl
theorem a_smul (t : R) : fstA (t • x)=t • fstA x := rfl
theorem b_smul (t : R) : sndB (t • x)=t • sndB x := rfl
theorem l_smul (t : R) : left (t • x)=t • left x := rfl
theorem r_smul (t : R) : right (t • x)=t • right x := rfl

def derivative : Module.End R (State m R) where
  toFun := slope E U x
  map_add' y z := by
    simp only [slope,a_add,b_add,l_add,r_add,take_add,(bal_add _ _ _).1,(bal_add _ _ _).2,
      (part_add _ _ _ 0).1,(part_add _ 0 _ _).2,Matrix.mul_add,put_add]
    congr 1 <;> abel
  map_smul' t y := by
    change slope E U x (t • y)=t • slope E U x y
    simp only [slope,a_smul,b_smul,l_smul,r_smul,take_smul,(bal_smul _ _ _).1,
      (bal_smul _ _ _).2,(part_smul _ _ _).1,(part_smul _ _ _).2,Matrix.mul_smul,
      put_smul,smul_add,smul_sub]

theorem expansion (t : R) :
    eq E U (x+t • y)=eq E U x+t • slope E U x y + t^2 • sqPart y := by
  simp only [eq,slope,sqPart,a_add,b_add,l_add,r_add,a_smul,b_smul,l_smul,r_smul,
    take_add,take_smul,(bal_add _ _ _).1,(bal_add _ _ _).2,(bal_smul _ _ _).1,
    (bal_smul _ _ _).2,(part_add _ _ _ 0).1,(part_add _ 0 _ _).2,(part_smul _ _ _).1,
    (part_smul _ _ _).2,Matrix.mul_add,Matrix.mul_smul,put_smul,put_add,smul_add,smul_sub,
    smul_smul,pow_two]
  congr 1 <;> abel

theorem jac_det : (jac E U x).det=LinearMap.det (derivative E U x) := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun R (Pos m))]
  congr 1

theorem regular (d : IsUnit (jac E U x).det) :
    Function.Injective (slope E U x) := by
  rw [jac_det,← LinearMap.isUnit_iff_isUnit_det] at d
  obtain ⟨f,h⟩ := isUnit_iff_exists_inv'.mp d
  exact Function.LeftInverse.injective (f:=slope E U x) (g:=f) fun y =>
    congrArg (fun a : Module.End R (State m R) => a y) h

end SP03.Series.Gauge.Plane
end


module
public import SP03.SmallMixed
public import SP03.CentralDifferential

/-! The derivative of the completed system. The data variations are
realized by derivations, including at non-extreme stationary points. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Matrix
variable {m : ℕ} {U Z T H : ComplexMat m}

def dg (Z H : ComplexMat m) := sharp H * Z + sharp Z * H
def dm (Z H : ComplexMat m) := sharp H * rot Z + sharp Z * rot H
def dw (Z H : ComplexMat m) := dm Z H + sharp (dm Z H)
def db (Z H : ComplexMat m) := dm Z H - sharp (dm Z H)
def edge (U Z H : ComplexMat m) :=
  fixup (middle Z) Z (bracket H U) +
    cm (middle Z) (cm (dw Z H) (odd (bracket Z U)))

def jac (U Z : ComplexMat m) : Module.End ℂ (ComplexMat m) where
  toFun H := dg Z H + (db Z H + edge U Z H)
  map_add' H K := by
    have p : bracket (H+K) U = bracket H U + bracket K U := by
      simp only [bracket,sharp_add,Matrix.add_mul,Matrix.mul_add]; abel
    have a : dm Z (H+K)=dm Z H + dm Z K := by
      simp only [dm,sharp_add,Matrix.add_mul,Matrix.mul_add,rot_add]; abel
    have w : dw Z (H+K)=dw Z H + dw Z K := by simp only [dw,a,sharp_add]; abel
    have l (A B C : ComplexMat m) : cm (A+B) C=cm A C+cm B C := by
      simp only [cm,Matrix.add_mul,Matrix.mul_add]; abel
    rw [edge,p,fixup_add,w,l,cm_add]
    simp only [edge,dg,db,a,sharp_add,Matrix.add_mul,Matrix.mul_add]; abel
  map_smul' t H := by
    have l (A B : ComplexMat m) : cm (t • A) B=t • cm A B := by
      simp [cm,smul_sub]
    have a : dm Z (t • H)=t • dm Z H := by
      simp [dm,smul_add]
    have w : dw Z (t • H)=t • dw Z H := by rw [dw,dw,a,sharp_smul,smul_add]
    rw [edge,br_scale,fixup_scale,w,l,cm_smul]
    simp only [edge,dg,db,a,sharp_smul,Matrix.smul_mul,Matrix.mul_smul,
      RingHom.id_apply,smul_add,smul_sub]

theorem adj_edge (h : Stationary U Z) (H : ComplexMat m) :
    sharp (edge U Z H) = -edge U Z H := by
  have r := reflected h
  have a : sharp (dw Z H)=dw Z H := by rw [dw,sharp_add,sharp_sharp,add_comm]
  have k : sharp (odd (bracket Z U)) = -odd (bracket Z U) := by
    rw [adj_odd,adj_bracket,odd,odd,rot_neg]; abel
  rw [edge,sharp_add,adj_fixup r _ (adj_bracket _ _),adj_cm,adj_cm,r.adj,a,k,cm_neg,neg_neg,cm_neg,cm_neg]
  abel

theorem adj_db (Z H : ComplexMat m) : sharp (db Z H) = -db Z H := by
  rw [db,sharp_sub,sharp_sharp,neg_sub]

namespace D
variable (δ : Derivation ℚ ℂ ℂ)

theorem add (A B : ComplexMat m) : md δ (A+B)=md δ A+md δ B := by
  ext i j; simp [md]
theorem neg (A : ComplexMat m) : md δ (-A) = -md δ A := by ext i j; simp [md]
theorem one : md δ (1 : ComplexMat m)=0 := by
  ext i j; by_cases e : i=j <;> simp [md,e]
theorem rotate (A : ComplexMat m) : md δ (rot A)=rot (md δ A) := by
  rw [rot,neg,md_flip,rot]
theorem comm (A B : ComplexMat m) :
    md δ (cm A B)=cm (md δ A) B + cm A (md δ B) := by
  simp only [cm,md_sub0,md_mul]; abel
theorem bracket' (A B : ComplexMat m) :
    md δ (bracket A B)=bracket (md δ A) B + bracket A (md δ B) := by
  simp only [bracket,md_sub0,md_mul,md_adj]; abel
theorem middle' (A : ComplexMat m) : md δ (middle A) = dm A (md δ A) := by
  rw [middle,md_mul,md_adj,rotate,dm]
theorem wall' (A : ComplexMat m) : md δ (wall A) = dw A (md δ A) := by
  rw [show wall A=middle A+sharp (middle A) by rw [wall,middle,sharp_mul,sharp_sharp],
    add,md_adj,middle',dw]
theorem base' (A : ComplexMat m) : md δ (base A) = db A (md δ A) := by
  rw [show base A=middle A-sharp (middle A) by rw [base,bracket,middle,sharp_mul,sharp_sharp],
    md_sub0,md_adj,middle',db]
theorem even' (A : ComplexMat m) : md δ (even A)=even (md δ A) := by
  rw [even,add,rotate,even]
theorem odd' (A : ComplexMat m) : md δ (odd A)=odd (md δ A) := by
  rw [odd,md_sub0,rotate,odd]
end D

theorem differentiate (h : Stationary U Z) (δ : Derivation ℚ ℂ ℂ) :
    jac U Z (md δ Z) + fixup (middle Z) Z (bracket Z (md δ U)) = 0 := by
  have g := congrArg (md δ) (sharp_sp.mp h.sp)
  rw [md_mul,md_adj,D.one] at g
  have b := congrArg (md δ) h.zero
  rw [D.base',md_nil] at b
  have l := congrArg (md δ) h.left
  rw [D.even',D.bracket',md_nil] at l
  have r := congrArg (md δ) h.right
  rw [D.comm,D.wall',D.odd',D.bracket',md_nil] at r
  change dg Z (md δ Z) + (db Z (md δ Z) + edge U Z (md δ Z)) + _ = 0
  rw [show dg Z (md δ Z)=0 from g,b,zero_add,zero_add,edge,add_right_comm,← fixup_add,
    fixup,l,eight_eq,smul_zero,zero_add,← cm_add,add_comm (cm (wall Z) _),r,cm_zero]

theorem variations (h : Stationary U Z) (a : AlgebraicIndependent ℚ (flat U))
    (b : sharp T = -T) : fixup (middle Z) Z T ∈ LinearMap.range (jac U Z) := by
  obtain ⟨δ,v⟩ := independent_free a (flat (Z * T))
  have y : md δ U=Z*T := Matrix.ext fun i j => v (i,j)
  have f : bracket Z (Z*T)= (2:ℂ) • T := by
    rw [bracket,sharp_mul,← Matrix.mul_assoc,sharp_sp.mp h.sp,one_mul,
      Matrix.mul_assoc,sharp_sp.mp h.sp,Matrix.mul_one,b,sub_neg_eq_add,two_smul]
  have k := differentiate h δ
  rw [y,f,fixup_scale] at k
  refine ⟨-((2:ℂ)⁻¹ • md δ Z),?_⟩
  rw [map_neg,map_smul,eq_neg_of_add_eq_zero_left k,smul_neg,neg_neg,
    inv_smul_smul₀ (by norm_num : (2:ℂ)≠0)]

end SP03.Series.Small
end

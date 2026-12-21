module
public import SP03.SteinEquations

/-! Invert the Stein operator on the full matrix space and preserve symmetry. -/
@[expose] public section
noncomputable section
namespace SP03.Stein
open Matrix
variable {m : ℕ}

abbrev Cell (m : ℕ) := Fin m × Fin m
abbrev Block (m : ℕ) (R : Type) := Matrix (Fin m) (Fin m) R
variable {R : Type} [CommRing R]
def tensor (C : Block m R) : Matrix (Cell m) (Cell m) R :=
  of fun i j => C i.1 j.1*C i.2 j.2
def pencil (B a : Block m R) := tensor B-tensor a
def operator (C : Sq m) := pencil C 1
def Regular (C : Sq m) := IsUnit (operator C).det
def Omega (C : Sq m) := IsUnit (lead C).det ∧ Regular C
def vec (Y : Sq m) : Cell m → ℂ := fun i => Y i.1 i.2
def unvec (x : Cell m → ℂ) : Sq m := of fun i j => x (i,j)
def solve (C R : Sq m) := unvec ((operator C)⁻¹ *ᵥ vec R)
def first (b C : Sq m) := solve C (rhs C bᵀ)
def second (c C : Sq m) := solve Cᵀ (rhs Cᵀ c)
def psi (b c C : Sq m) := value (lead C) (first b C) (second c C) b c

theorem vec_inj : Function.Injective (vec (m:=m)) :=
  fun _ _ e => congrArg unvec e

theorem tensor_action (C Y : Sq m) : tensor C *ᵥ vec Y = vec (C*Y*Cᵀ) := by
  funext i
  rw [Matrix.mul_assoc]
  simp only [tensor,mulVec,dotProduct,Fintype.sum_prod_type,of_apply,vec,
    Matrix.mul_apply,Finset.mul_sum,transpose_apply]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem pencil_action (B a Y : Sq m) : pencil B a *ᵥ vec Y = vec (B*Y*Bᵀ-a*Y*aᵀ) := by
  rw [pencil,sub_mulVec,tensor_action,tensor_action]
  rfl

theorem operator_action (C Y : Sq m) : operator C *ᵥ vec Y = vec (action C Y) := by
  rw [operator,pencil_action,transpose_one,Matrix.one_mul,Matrix.mul_one,action]

variable {C Y Z : Sq m}
theorem regular_iff : Regular C ↔ Function.Injective (action C) := by
  rw [Regular,← isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit]
  constructor
  · intro h A B e
    exact vec_inj (h (by rw [operator_action,operator_action,e]))
  · intro h x y e
    change operator C *ᵥ vec (unvec x) = operator C *ᵥ vec (unvec y) at e
    rw [operator_action,operator_action] at e
    exact congrArg vec (h (vec_inj e))

theorem regular_trans (h : Regular C) : Regular Cᵀ := by
  have t : operator Cᵀ = (operator C)ᵀ := by
    unfold operator pencil
    rw [transpose_sub]
    have e (A : Sq m) : (tensor A)ᵀ=tensor Aᵀ := rfl
    rw [e,e,transpose_one]
  rwa [Regular,t,det_transpose]

theorem solve_iff (h : Regular C) : action C Y=Z ↔ Y=solve C Z := by
  have e : action C (solve C Z)=Z := by
    apply vec_inj
    rw [← operator_action,solve,show ∀ v : Cell m → ℂ, vec (unvec v)=v from fun v => rfl,
      mulVec_mulVec,mul_nonsing_inv _ h,one_mulVec]
  exact ⟨fun h' => (regular_iff.mp h) (h'.trans e.symm),fun h' => h' ▸ e⟩

theorem solve_symm (h : Regular C) (b : Sq m) :
    (solve C (rhs C b))ᵀ=solve C (rhs C b) := by
  apply (solve_iff h).mp
  have e (Y : Sq m) : action C Yᵀ = (action C Y)ᵀ := by
    rw [action,action,transpose_sub,transpose_mul,transpose_transpose,transpose_mul,Matrix.mul_assoc]
  have r : (rhs C b)ᵀ = rhs C b := by
    rw [rhs,transpose_add,transpose_mul,transpose_mul,transpose_transpose,transpose_transpose,add_comm]
  rw [e,(solve_iff h).mpr rfl,r]

theorem normalized_iff (o : Omega C) (b c d : Sq m) (X : ComplexMat m)
    (a : X.toBlocks₁₁=lead C) :
    Critical (unitData b c d) X ↔ psi b c C=d ∧ X=chart (lead C) (first b C) (second c C) := by
  obtain ⟨h,r⟩ := o
  constructor
  · intro g
    obtain ⟨S,T,s,t,e⟩ := extract (by rwa [a]) g.1
    rw [a] at e
    rw [e,chart_critical h s t,var_lead,solve_iff r,solve_iff (regular_trans r)] at g
    obtain ⟨rfl,rfl,v⟩ := g
    exact ⟨v,e⟩
  · rintro ⟨v,rfl⟩
    rw [first,second,chart_critical h (solve_symm r bᵀ) (solve_symm (regular_trans r) c),var_lead,
      solve_iff r,solve_iff (regular_trans r)]
    exact ⟨rfl,rfl,v⟩

end SP03.Stein

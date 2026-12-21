module
public import SP03.AsymCount

/-! Signed quarter-turns independently at all coordinates except the first. -/
@[expose] public section
noncomputable section
namespace SP03.Fan
open Matrix PrimeLift PrimeFiber Matching

variable {r : ℕ}
abbrev Data (r : ℕ) := Idx (r+1) → ℂ
abbrev first : Idx (r+1) := .inl 0
def Plain (X : ComplexMat (r+1)) : Prop := ∀ j : Fin r,
  X first (.inl j.succ) ≠ 0 ∧ X first (.inr j.succ) = 0 ∧
    X (.inl j.succ) first=X first (.inl j.succ) ∧ X (.inr j.succ) first=0
def Broad (X : ComplexMat (r+1)) := ∀ j : Fin r, hit X 0 j.succ

abbrev Mask (r : ℕ) := Fin r → Bool
def bit (b : Mask r) (i : Fin (r+1)) : Bool := Fin.cases false b i
def signAt (u : Mask r) (i : Fin (r+1)) : ℂ := if bit u i then -1 else 1
def perm (b : Mask r) : Idx (r+1) → Idx (r+1)
  | .inl i => if bit b i then .inr i else .inl i
  | .inr i => if bit b i then .inl i else .inr i
def coeff (b u : Mask r) : Idx (r+1) → ℂ
  | .inl i => signAt u i
  | .inr i => signAt u i * signAt b i

theorem perm_inv (b : Mask r) (i : Idx (r+1)) : perm b (perm b i)=i := by
  cases i with
  | inl i => cases e : bit b i <;> simp [perm,e]
  | inr i => cases e : bit b i <;> simp [perm,e]

theorem sign_sq (u : Mask r) (i : Fin (r+1)) : signAt u i * signAt u i=1 := by
  unfold signAt; split <;> norm_num
theorem sign_ne (u : Mask r) (i : Fin (r+1)) : signAt u i≠0 :=
  left_ne_zero_of_mul_eq_one (sign_sq _ _)
theorem coeff_sq (b u : Mask r) (i : Idx (r+1)) : coeff b u i * coeff b u i=1 := by
  cases i <;> simp only [coeff]
  · exact sign_sq _ _
  · rw [mul_mul_mul_comm,sign_sq,sign_sq,one_mul]
theorem fixed_sign (δ : Derivation ℚ ℂ ℂ) (b u : Mask r) (i : Idx (r+1)) : δ (coeff b u i)=0 := by
  have z (s : Mask r) (i) : δ (signAt s i)=0 := by unfold signAt; split <;> simp
  cases i <;> simp [coeff,z,Derivation.leibniz]

def rotation (b u : Mask r) : ComplexMat (r+1) :=
  of fun i j => if perm b i=j then coeff b u i else 0

theorem rotated (b u v : Mask r) (X : ComplexMat (r+1)) (i j : Idx (r+1)) :
    act (rotation b u) (rotation b v) X i j =
      coeff b u i * X (perm b i) (perm b j) * coeff b v j := by
  simp [act,rotation,Matrix.mul_apply,ite_mul,mul_ite]

theorem changed (b u v : Mask r) (d : Data r) :
    act (rotation b u) (rotation b v) (diagonal d) =
      diagonal (fun i => coeff b u i * d (perm b i) * coeff b v i) := by
  have h : Function.Injective (perm b) := (show Function.LeftInverse (perm b) (perm b)
    from perm_inv b).injective
  ext i j
  by_cases e : i=j
  · subst j; simp [rotated]
  · simp [rotated,e,h.ne e]

theorem rot_rigid (b u : Mask r) : Rigid (rotation b u) := by
  constructor
  · apply mul_eq_one_comm.mp
    have h := changed b u u (fun _ => 1)
    simpa only [diagonal_one,mul_one,coeff_sq,act,Matrix.mul_one] using h
  · have h : Sp (rotation b u)ᵀ := by
      rw [Sp,transpose_transpose]
      change act (rotation b u) (rotation b u) (std (r+1) ℂ) = _
      ext i j
      rw [rotated]
      rcases i with i|i <;> rcases j with j|j <;>
        by_cases e : i=j
      all_goals
        first
        | subst j; cases w : bit b i <;>
          simp [perm,coeff,std_blocks,w,signAt] <;> split <;> norm_num
        | cases w : bit b i <;> cases z : bit b j <;>
          simp [perm,std_blocks,w,z,e]
    simpa [Sp] using sp_reverse h
  · intro δ
    ext i j
    simp only [md,Matrix.map_apply,rotation,Matrix.of_apply]
    split
    · exact fixed_sign δ _ _ _
    · exact map_zero _

def request (b u v : Mask r) (d : Data r) (i : Idx (r+1)) :=
  coeff b u (perm b i)*d (perm b i)*coeff b v (perm b i)

theorem requested {d : Data r} (a : AlgebraicIndependent ℚ d) (b u v : Mask r) :
    AlgebraicIndependent ℚ (request b u v d) := by
  apply dense_data a
  intro δ e i
  have g (u : Mask r) : δ (coeff b u i)=0 := by
    exact fixed_sign δ _ _ _
  have n (u : Mask r) := left_ne_zero_of_mul_eq_one (coeff_sq b u i)
  have p := e (perm b i)
  simpa [request,perm_inv,Derivation.leibniz,g,n] using p

theorem return_diag (b u v : Mask r) (d : Data r) :
    act (rotation b u) (rotation b v) (diagonal (request b u v d))=diagonal d := by
  rw [changed]
  congr 1
  funext i
  rw [request,perm_inv]
  calc
    _ = (coeff b u i * coeff b u i) * d i * (coeff b v i * coeff b v i) := by ring
    _ = d i := by rw [coeff_sq,coeff_sq,one_mul,mul_one]

end SP03.Fan

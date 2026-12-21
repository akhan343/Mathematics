module
public import SP03.Moments
public import SP03.Boundary

/-! Quadratic rows for homogeneous critical equations in the original
entries, with both left and right versions. -/
@[expose] public section
noncomputable section
namespace SP03.Projective
open Matrix Module
variable {m : ℕ} {R S : Type} [CommRing R] [CommRing S]

abbrev HIndex (m : ℕ) := Option (Entry m)
abbrev HVec (m : ℕ) (R : Type) := HIndex m → R
abbrev ZData (m : ℕ) := MvPolynomial (Entry m) ℤ
def symbols (m : ℕ) : Mat m (ZData m) := Matrix.of fun i j => MvPolynomial.X (i,j)

def J (m : ℕ) (R : Type) [CommRing R] : Mat m R := fromBlocks 0 1 (-1) 0
def orient (b : Bool) (X : Mat m R) := if b then Xᵀ else X
def mat (x : HVec m R) : Mat m R := Matrix.of fun i j => x (some (i,j))
def homogenize (t : ℂ) (X : ComplexMat m) : HVec m ℂ := fun k =>
  match k with
  | none => t
  | some i => flat X i

def polarized (U : Mat m R) (b : Bool) (X Y : Mat m R) (t u : R) : Mat m R :=
  let A := (t • U - X)ᵀ * Y * J m R
  if b then Xᵀ * J m R * Y - (t*u) • J m R else A + Aᵀ

abbrev QuadRow (m : ℕ) := Bool × Bool × Entry m
def quad (U : Mat m R) (r : QuadRow m) (x y : HVec m R) : R :=
  polarized (orient r.1 U) r.2.1 (orient r.1 (mat x)) (orient r.1 (mat y))
    (x none) (y none) r.2.2.1 r.2.2.2

theorem mat_add (x y : HVec m R) : mat (x+y) = mat x + mat y := rfl
theorem mat_smul (v : R) (x : HVec m R) : mat (v • x) = v • mat x := rfl

theorem pol_left (U X Y Z : Mat m R) (t u v : R) (a : Bool) :
    polarized U a (X+Y) Z (t+u) v = polarized U a X Z t v + polarized U a Y Z u v := by
  cases a <;> simp only [polarized,ite_false,ite_true,Bool.false_eq_true,
    transpose_add,add_mul,add_smul,add_sub_add_comm]
  abel

theorem pol_right (U X Y Z : Mat m R) (t u v : R) (a : Bool) :
    polarized U a X (Y+Z) t (u+v) = polarized U a X Y t u + polarized U a X Z t v := by
  cases a <;> simp only [polarized,ite_false,ite_true,Bool.false_eq_true,
    transpose_add,mul_add,add_smul,Matrix.add_mul] <;> abel

theorem pol_smul_left (U X Y : Mat m R) (c t u : R) (a : Bool) :
    polarized U a (c • X) Y (c*t) u = c • polarized U a X Y t u := by
  cases a <;> simp [polarized,mul_smul,smul_add,smul_sub,mul_assoc,Matrix.sub_mul]

theorem pol_smul_right (U X Y : Mat m R) (c t u : R) (a : Bool) :
    polarized U a X (c • Y) t (c*u) = c • polarized U a X Y t u := by
  cases a <;> simp [polarized,mul_left_comm t c,mul_smul,smul_add,smul_sub]

def bilinearRow (U : Mat m R) (r : QuadRow m) :
    (HVec m R) →ₗ[R] (HVec m R) →ₗ[R] R where
  toFun x := {
    toFun := quad U r x
    map_add' y z := by
      simp only [quad,mat_add,Pi.add_apply]
      rw [show orient r.1 (mat y + mat z) = orient r.1 (mat y) + orient r.1 (mat z) by
        unfold orient; split <;> simp,pol_right]
      rfl
    map_smul' c y := by
      simp only [quad,mat_smul,Pi.smul_apply,smul_eq_mul]
      rw [show orient r.1 (c • mat y) = c • orient r.1 (mat y) by
        unfold orient; split <;> simp,pol_smul_right]
      rfl }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change quad _ _ (x+y) z = quad U r x z + quad U r y z
    simp only [quad,mat_add,Pi.add_apply]
    rw [show orient r.1 (mat x + mat y) = orient r.1 (mat x) + orient r.1 (mat y) by
      unfold orient; split <;> simp,pol_left]
    rfl
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    change quad U r (c • x) z = c • quad U r x z
    simp only [quad,mat_smul,Pi.smul_apply,smul_eq_mul]
    rw [show orient r.1 (c • mat x) = c • orient r.1 (mat x) by
      unfold orient; split <;> simp,pol_smul_left]
    rfl

def QRows (U : Mat m R) : Matrix (QuadRow m) (HIndex m × HIndex m) R :=
  Matrix.of fun r j => quad U r (Pi.single j.1 1) (Pi.single j.2 1)

theorem J_map (f : R →+* S) : (J m R).map f = J m S := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [J,Matrix.one_apply,apply_ite f]

theorem map_quad (f : R →+* S) (U : Mat m R) (r : QuadRow m) (x y : HVec m R) :
    f (quad U r x y) = quad (U.map f) r (f ∘ x) (f ∘ y) := by
  have eo (b) (M : Mat m R) : (orient b M).map f = orient b (M.map f) := by
    cases b <;> rfl
  have em (v : HVec m R) : (mat v).map f = mat (f ∘ v) := rfl
  have sm (s : R) (M : Mat m R) : (s • M).map f = f s • M.map f := by
    ext i j; simp
  have tr (M : Mat m R) : Mᵀ.map f = (M.map f)ᵀ := rfl
  unfold quad polarized
  simp only [Function.comp_apply]
  split <;>
    rw [← Matrix.map_apply (f:=f)] <;>
    simp only [Matrix.map_add _ (map_add f),Matrix.map_sub _ (map_sub f),Matrix.map_mul,
      tr,eo,em,J_map,sm,map_mul]

theorem symbol_map (u : Coords m) : (symbols m).map (integerEval u) = matrixOf u := by
  ext i j
  simp [integerEval,symbols,matrixOf]

theorem map_single {σ : Type} [DecidableEq σ] (f : R →+* S) (i : σ) :
    f ∘ Pi.single i 1 = (Pi.single i 1 : σ → S) := by
  funext j
  simp [Pi.single_apply,apply_ite f]

theorem expand_single {σ : Type} [Fintype σ] [DecidableEq σ] (x : σ → R) :
    ∑ i, x i • (Pi.single i 1 : σ → R) = x := by
  funext j
  simp [Finset.sum_apply,Pi.single_apply]

theorem eval_QRows (u : Coords m) (r : QuadRow m) (x : HVec m ℂ) :
    ∑ j, integerEval u (QRows (symbols m) r j) * (x j.1 * x j.2) =
      quad (matrixOf u) r x x := by
  let B := bilinearRow (matrixOf u) r
  have e : B x x = B (∑ i, x i • (Pi.single i 1 : HVec m ℂ))
      (∑ j, x j • (Pi.single j 1 : HVec m ℂ)) := by rw [expand_single]
  conv => rhs; change B x x; rw [e]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [QRows,Matrix.of_apply,map_quad,symbol_map,map_single,map_sum,map_smul,
    LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change quad _ _ _ _ * _ = x i * (x j * quad (matrixOf u) r _ _)
  ring

theorem transpose_critical {U X : ComplexMat m} (c : critical U X) :
    critical Uᵀ Xᵀ := by
  obtain ⟨s,K,⟨k,e⟩,_⟩ := normal_iff.mp c
  rw [polynomial_system]
  refine ⟨by rw [Sp,transpose_transpose,sp_reverse s],?_⟩
  rw [skew,residual,← transpose_sub,transpose_transpose,e,add_sub_cancel_left]
  simp only [transpose_mul,transpose_transpose,std_transpose,show Kᵀ = _ from k,
    mul_neg,neg_mul,neg_neg,Matrix.mul_assoc]

theorem quad_critical {U X : ComplexMat m} (c : critical U X) (r : QuadRow m) :
    quad U r (homogenize 1 X) (homogenize 1 X) = 0 := by
  have e : mat (homogenize 1 X) = X := rfl
  have o : critical (orient r.1 U) (orient r.1 X) := by
    unfold orient
    split
    · exact transpose_critical c
    · exact c
  obtain ⟨sp,sk⟩ := polynomial_system.mp o
  have h : J m ℂ = std m ℂ := std_blocks.symm
  simp only [quad,e,polarized,homogenize,h,one_mul,one_smul]
  split
  · rw [show (orient r.1 X)ᵀ * std m ℂ * orient r.1 X = _ from sp,sub_self,Matrix.zero_apply]
  · exact congrArg (fun M : ComplexMat m => M r.2.2.1 r.2.2.2)
      (add_eq_zero_iff_eq_neg.mpr (neg_eq_iff_eq_neg.mp (Eq.symm sk)))

theorem quad_infinity {U Y : ComplexMat 2} (h : Boundary.AtInfinity U Y) (r : QuadRow 2) :
    quad U r (homogenize 0 Y) (homogenize 0 Y) = 0 := by
  have e : mat (homogenize 0 Y) = Y := rfl
  obtain ⟨_,a,b,c,d⟩ := h
  rcases r with ⟨i,j,k⟩
  simp only [quad,e]
  cases i <;> cases j <;>
    simp only [polarized,orient,show J 2 ℂ = std 2 ℂ from std_blocks.symm,homogenize,
      zero_smul,zero_sub,zero_mul,transpose_neg,neg_mul,transpose_transpose,ite_true,ite_false,
      Bool.false_eq_true,a,b,c,d,neg_zero,transpose_zero,add_zero,sub_zero,Matrix.zero_apply]

theorem vanishes_Q {I : Type} (u : Coords m) (z : HIndex m → I → ℂ)
    (valid : ∀ i r, quad (matrixOf u) r (fun a => z a i) (fun a => z a i) = 0) :
    Vanishes (integerEval u) (QRows (symbols m)) (tensor z z) := by
  intro r
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,tensor,Pi.mul_apply]
  exact (eval_QRows u r (fun a => z a i)).trans (valid i r)

end SP03.Projective
end

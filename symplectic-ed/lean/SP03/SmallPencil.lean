module
public import SP03.FirstOrder
public import SP03.PartialBlocks

/-! The two projections of an independent direction have simple symplectic pencils. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Matrix Filter Topology Pencil

variable {m : ℕ} {K : Type} [Field K] {U : ComplexMat m} {e : ℂ}

def rot (A : Mat m K) := -flipJ A

@[simp] theorem rot_rot (A : Mat m K) : rot (rot A) = A := by
  simp [rot,flipJ,Matrix.mul_assoc,← Matrix.mul_assoc (std m K) (std m K)]
@[simp] theorem rot_mul (A B : Mat m K) : rot (A*B) = rot A * rot B := by
  simp [rot,flipJ,Matrix.mul_assoc,← Matrix.mul_assoc (std m K) (std m K)]
@[simp] theorem rot_adj (A : Mat m K) : rot (sharp A) = sharp (rot A) := by
  simp [rot,flipJ,sharp,Matrix.mul_assoc,← Matrix.mul_assoc (std m K) (std m K)]
@[simp] theorem rot_smul (x : K) (A : Mat m K) : rot (x • A) = x • rot A := by
  simp [rot]
@[simp] theorem rot_add (A B : Mat m K) : rot (A+B) = rot A + rot B := by
  simp [rot,add_comm]
@[simp] theorem rot_sub (A B : Mat m K) : rot (A-B) = rot A - rot B := by
  simp only [rot,flipJ,Matrix.mul_sub,Matrix.sub_mul]; abel
@[simp] theorem rot_zero : rot (0 : Mat m K) = 0 := by simp [rot,flipJ]
@[simp] theorem rot_neg (A : Mat m K) : rot (-A) = -rot A := by simp [rot,flipJ]
@[simp] theorem rot_one : rot (1 : Mat m K) = 1 := by simp [rot,flipJ]

def proj (e : ℂ) (U : ComplexMat m) := U + e • rot U

theorem proj_rot (s : e * e = 1) (U : ComplexMat m) :
    rot (proj e U) = e • proj e U := by
  rw [proj,rot_add,rot_smul,rot_rot,smul_add,smul_smul,s,one_smul,add_comm]

theorem sp_mul {A B : Mat m K} (a : Sp A) (b : Sp B) : Sp (A*B) := by
  rw [sharp_sp,sharp_mul,← Matrix.mul_assoc,Matrix.mul_assoc (sharp B),
    sharp_sp.mp a,Matrix.mul_one,sharp_sp.mp b]

theorem map_proj (f : ℂ ≃+* ℂ) (s : e * e = 1) (U : ComplexMat m) :
    f.mapMatrix (proj e U) = proj e (f.mapMatrix U) := by
  have k : f e=e := by
    rcases sq_eq_one_iff.mp (show e^2=1 by rw [pow_two,s]) with rfl|rfl <;> simp
  have q : f.mapMatrix (rot U) = rot (f.mapMatrix U) := by
    rw [rot,map_neg,rot]
    exact congrArg Neg.neg (map_flip f.toRingHom U)
  rw [proj,proj,map_add,← q]
  congr 1
  ext i j
  change f (e*rot U i j) = e*f (rot U i j)
  rw [map_mul,k]

theorem map_split (f : ℂ ≃+* ℂ) (h : Split U) : Split (f.mapMatrix U) := by
  obtain ⟨R,d,⟨i,n⟩,s,g⟩ := h
  have j : f.mapMatrix (std m ℂ) = std m ℂ := by
    rw [std_blocks]
    ext i k
    rcases i with i|i <;> rcases k with k|k <;> simp [Matrix.one_apply,apply_ite f]
  have tr (A : ComplexMat m) : f.mapMatrix Aᵀ = (f.mapMatrix A)ᵀ := rfl
  refine ⟨f.mapMatrix R,f ∘ d,⟨f.injective.comp i,fun k => (map_ne_zero_iff f f.injective).mpr (n k)⟩,?_,?_⟩
  · have t := congrArg f.mapMatrix (show Rᵀ * std m ℂ * R = std m ℂ from s)
    simpa only [Sp,map_mul,tr,j] using t
  · have t := congrArg f.mapMatrix g
    have p : f.mapMatrix (paired d) = paired (f ∘ d) := by
      rw [paired_diag,paired_diag]
      ext i k
      by_cases a : i = k <;> simp [a]
    simpa only [gram,jd,map_mul,tr,j,p] using t

theorem example_projection (s : e * e = 1) (m : ℕ) :
    ∃ (A R : ComplexMat m) (d : Fin m → ℂ), Sp R ∧ good d ∧ proj e A * R = refMat d := by
  let d (i : Fin m) : ℂ := ((i.val+1 : ℕ) : ℂ)
  have ok : good d := by
    constructor
    · intro i j h
      unfold d at h
      have k : i.val + 1 = j.val + 1 := by exact_mod_cast h
      exact Fin.ext (Nat.add_right_cancel k)
    · intro i
      unfold d
      exact_mod_cast Nat.succ_ne_zero i.val
  choose w hw using fun i => IsAlgClosed.exists_pow_nat_eq (e*d i) (n:=2) (by decide)
  have k (i) : e * w i * w i = d i := by
    rw [mul_assoc,← sq,hw,← mul_assoc,s,one_mul]
  have n (i) : w i ≠ 0 := fun h => ok.2 i (by rw [← k,h,mul_zero])
  let A := halves (diagonal w) 0
  let R := halves (diagonal fun i => (w i)⁻¹) (diagonal w)
  refine ⟨A,R,d,?_,ok,?_⟩
  · simp only [Sp,std_blocks,R,halves,fromBlocks_multiply,fromBlocks_transpose]
    simp [diagonal_mul_diagonal,n]
    ext i j; by_cases h : i=j <;> simp [h]
  · have t : rot A = halves 0 (diagonal w) := by
      simp only [rot,flipJ,A,std_blocks,halves,fromBlocks_multiply,fromBlocks_neg]
      simp only [Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,Matrix.mul_one,
        neg_mul,mul_neg,neg_neg,add_zero,neg_zero]
    rw [proj,t]
    simp only [A,R,refMat,halves,fromBlocks_smul,fromBlocks_add,fromBlocks_multiply]
    simp [← diagonal_smul,diagonal_mul_diagonal,n,k]

theorem projected_split (s : e * e = 1) (a : AlgebraicIndependent ℚ (flat U)) :
    Split (proj e U) := by
  obtain ⟨A,R,d,sp,g,t⟩ := example_projection s m
  let h (v : Coords m) := flat (proj e (matrixOf v)*R)
  have c : Continuous h := by
    have l : Continuous (matrixOf (m:=m)) := continuous_matrix fun i j => continuous_apply (i,j)
    have r : Continuous (fun v : Coords m => proj e (matrixOf v)*R) := by
      unfold proj rot flipJ
      fun_prop
    exact continuous_pi fun i => r.matrix_elem i.1 i.2
  have u : Tendsto h (𝓝 (flat A)) (𝓝 (flat (refMat d))) := by
    have v := c.continuousAt (x:=flat A) |>.tendsto
    simpa only [h,matrix_flat,t] using v
  obtain ⟨v,b,z⟩ := independent_near _ (u.eventually (split_near g))
  obtain ⟨f,hf⟩ := conjugate b a
  have eq : f.mapMatrix (matrixOf v)=U := Matrix.ext fun i j => hf (i,j)
  have y : Split (proj e (matrixOf v)) := by
    simp only [h,matrix_flat] at z
    obtain ⟨T,x,i,b',w⟩ := z
    exact ⟨R*T,x,i,sp_mul sp b',by rw [← Matrix.mul_assoc,w]⟩
  simpa only [map_proj f s,eq] using map_split f y

end SP03.Series.Small
end

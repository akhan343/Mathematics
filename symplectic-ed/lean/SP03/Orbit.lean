module
public import SP03.SliceBound

/-! Infinitesimal symmetries of the specified Frobenius form
cut out a linear subspace containing the full critical set. -/
@[expose] public section
noncomputable section
namespace SP03
open Matrix Module
variable {m : ℕ} {U X : ComplexMat m}
abbrev OrbitBlock (m : ℕ) := Matrix (Fin m) (Fin m) ℂ
abbrev Parameters (m : ℕ) := OrbitBlock m × OrbitBlock m

def generator (B : OrbitBlock m) : ComplexMat m :=
  fromBlocks (B - Bᵀ) (B + Bᵀ) (-(B + Bᵀ)) (B - Bᵀ)

theorem generator_skew (B : OrbitBlock m) : (generator B)ᵀ = -generator B := by
  simp [generator,fromBlocks_transpose,fromBlocks_neg,neg_sub,add_comm]

theorem generator_lie (B : OrbitBlock m) : lie (generator B) := by
  rw [lie,generator_skew,neg_mul]
  simp [std_blocks,generator,fromBlocks_multiply]

theorem generator_add (B D : OrbitBlock m) :
    generator (B+D) = generator B + generator D := by
  rw [generator,generator,generator,fromBlocks_add,transpose_add]
  congr 1 <;> abel

theorem generator_smul (t : ℂ) (B : OrbitBlock m) :
    generator (t • B) = t • generator B := by
  simp [generator,fromBlocks_smul,smul_sub,smul_add]

theorem generator_zero {B : OrbitBlock m} (h : generator B = 0) : B = 0 := by
  have dif : B - Bᵀ = 0 := congrArg (fun A : ComplexMat m => A.toBlocks₁₁) h
  have sum : B + Bᵀ = 0 := congrArg (fun A : ComplexMat m => A.toBlocks₁₂) h
  rw [← sub_eq_zero.mp dif] at sum
  ext i j
  exact add_self_eq_zero.mp (congrArg (fun A : OrbitBlock m => A i j) sum)

def orbitMap (X : ComplexMat m) : Parameters m →ₗ[ℂ] ComplexMat m where
  toFun p := generator p.1 * X + X * generator p.2
  map_add' p q := by
    simp only [Prod.fst_add,Prod.snd_add,generator_add,Matrix.add_mul,Matrix.mul_add]
    abel
  map_smul' t p := by
    simp [generator_smul,smul_add]

theorem orbit_linear (U V : ComplexMat m) (t : ℂ) :
    orbitMap (U + t • V) = orbitMap U + t • orbitMap V := by
  apply LinearMap.ext
  intro p
  simp only [orbitMap,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,LinearMap.smul_apply,
    Matrix.add_mul, Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_add]
  abel

theorem orbit_tangent (s : Sp X) (p : Parameters m) :
    orbitMap X p ∈ (constraintJac X).ker := by
  apply Submodule.add_mem
  · change altPart X (generator p.1 * X) = 0
    have z := congrArg (fun A => Xᵀ * A * X)
      (show (generator p.1)ᵀ * std m ℂ + std m ℂ * generator p.1 = 0 from generator_lie _)
    simpa only [altPart,transpose_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc,
      Matrix.mul_zero,Matrix.zero_mul] using z
  · exact (tangent_iff s _).mpr ⟨_,generator_lie _,rfl⟩

theorem pairing_flip (U X : ComplexMat m) : pairing U X = pairing X U := by
  rw [pairing,pairing,← trace_transpose (Uᵀ*X),transpose_mul,transpose_transpose]

theorem orbit_skew (U X : ComplexMat m) (p : Parameters m) :
    pairing (orbitMap U p) X = -pairing U (orbitMap X p) := by
  change pairing (generator p.1 * U + U * generator p.2) X =
    -pairing U (generator p.1 * X + X * generator p.2)
  simp only [pairing,transpose_add,transpose_mul,generator_skew,mul_neg,neg_mul,
    Matrix.add_mul,Matrix.mul_add,trace_add,trace_neg,neg_add,Matrix.mul_assoc]
  rw [trace_mul_comm (generator p.2),Matrix.mul_assoc]

theorem orbit_orthogonal (c : critical U X) (p : Parameters m) :
    pairing X (orbitMap U p) = 0 := by
  have z : pairing X (orbitMap X p) = 0 := by
    apply add_self_eq_zero.mp
    exact eq_neg_iff_add_eq_zero.mp ((pairing_flip X _).trans (orbit_skew X X p))
  have e : pairing (U-X) (orbitMap X p) = 0 := by
    obtain ⟨H,h,t⟩ := (tangent_iff c.1 _).mp (orbit_tangent c.1 p)
    rw [t]
    exact c.2 _ h
  rw [pairing,transpose_sub,Matrix.sub_mul,trace_sub] at e
  change pairing U (orbitMap X p) - pairing X (orbitMap X p) = 0 at e
  rw [pairing_flip,orbit_skew,sub_eq_zero.mp e,z,neg_zero]

def frobeniusDual (m : ℕ) : ComplexMat m →ₗ[ℂ] Dual ℂ (ComplexMat m) where
  toFun X := {
    toFun := pairing X
    map_add' A B := by simp [pairing,Matrix.mul_add]
    map_smul' a A := by simp [pairing] }
  map_add' A B := by
    apply LinearMap.ext
    intro Y
    simp [pairing,Matrix.add_mul]
  map_smul' a A := by
    apply LinearMap.ext
    intro Y
    simp [pairing]

theorem frobenius_surjective (m : ℕ) : Function.Surjective (frobeniusDual m) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
  · rw [injective_iff_map_eq_zero]
    intro A h
    ext i j
    have t : pairing A (single i j 1) = 0 := DFunLike.congr_fun h (single i j 1)
    rw [pairing,trace_mul_comm,trace_single_mul,one_smul,transpose_apply] at t
    exact t
  · simp [Dual]

def orbitSlice (U : ComplexMat m) : Submodule ℂ (ComplexMat m) :=
  ((orbitMap U).dualMap.comp (frobeniusDual m)).ker

theorem orbitSlice_dimension (inj : Function.Injective (orbitMap U)) :
    finrank ℂ (orbitSlice U) = 2*m*m := by
  let T := (orbitMap U).dualMap.comp (frobeniusDual m)
  have h : Function.Surjective T :=
    (LinearMap.dualMap_surjective_of_injective inj).comp (frobenius_surjective m)
  have t := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h] at t
  have d : finrank ℂ (Dual ℂ (Parameters m)) = 2*m*m := by
    simp [Dual,Parameters,OrbitBlock,finrank_prod,Module.finrank_matrix]
    ring
  have c : finrank ℂ (ComplexMat m) = 4*m*m := by
    simp [ComplexMat,Mat,Idx,Module.finrank_matrix]
    ring
  simp only [finrank_top,d,c] at t
  change finrank ℂ T.ker = _
  rw [show 4*m*m = 2*m*m + 2*m*m by ring] at t
  omega

theorem mem_orbitSlice (c : critical U X) : X ∈ orbitSlice U := by
  apply LinearMap.mem_ker.mpr
  exact LinearMap.ext (orbit_orthogonal c)

end SP03
end

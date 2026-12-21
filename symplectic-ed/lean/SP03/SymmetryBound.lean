module
public import SP03.Orbit

/-! The fixed Frobenius form permits a linear slice with half the ambient
dimension. A diagonal witness certifies rank only. -/
@[expose] public section
noncomputable section
namespace SP03
open Filter Module Matrix
variable {m : ℕ}

theorem diagonal_rigidity {d : Idx m → ℂ} (inj : Function.Injective fun i => (d i)^2)
    {A B : ComplexMat m} (a : Aᵀ = -A) (b : Bᵀ = -B)
    (h : A * diagonal d + diagonal d * B = 0) : A = 0 := by
  have f (i j) : A i j * d j + d i * B i j = 0 := by
    have t := congrArg (fun M : ComplexMat m => M i j) h
    simpa [Matrix.mul_diagonal, Matrix.diagonal_mul] using t
  have r (i j) : A j i = -A i j := congrArg (fun M : ComplexMat m => M i j) a
  have s (i j) : B j i = -B i j := congrArg (fun M : ComplexMat m => M i j) b
  ext i j
  by_cases e : i = j
  · subst j
    exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp (r i i))
  have g := f j i
  rw [r i j,s i j] at g
  have k : A i j * (d j ^ 2 - d i ^ 2) = 0 := by
    linear_combination d j * f i j + d i * g
  exact (mul_eq_zero.mp k).resolve_right (sub_ne_zero.mpr (inj.ne (Ne.symm e)))

theorem diagonal_orbit {d : Idx m → ℂ} (inj : Function.Injective fun i => (d i)^2) :
    Function.Injective (orbitMap (diagonal d)) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨A,B⟩ h
  change generator A * diagonal d + diagonal d * generator B = 0 at h
  have rev := congrArg Matrix.transpose h
  rw [transpose_add,transpose_mul,transpose_mul,diagonal_transpose,
    generator_skew,generator_skew,neg_mul,mul_neg,← neg_add,transpose_zero,neg_eq_zero,add_comm] at rev
  exact Prod.ext
    (generator_zero (diagonal_rigidity inj (generator_skew A) (generator_skew B) h))
    (generator_zero (diagonal_rigidity inj (generator_skew B) (generator_skew A) rev))

theorem exists_full_orbit (m : ℕ) :
    ∃ u : Coords m, AlgebraicIndependent ℚ u ∧ Function.Injective (orbitMap (matrixOf u)) := by
  let e := Fintype.equivFin (Idx m)
  let d (i) : ℂ := ((e i).val : ℂ)
  have inj : Function.Injective fun i => (d i)^2 := by
    intro i j t
    have r : (e i).val^2 = (e j).val^2 := by
      change ((e i).val : ℂ)^2 = ((e j).val : ℂ)^2 at t
      exact_mod_cast t
    exact e.injective (Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) r))
  obtain ⟨u,a,_⟩ := independent_on_open (generic_good m)
  let w (t : ℂ) := flat (matrixOf u + t • diagonal d)
  have p : ∀ i, PolyFn fun t => w t i :=
    fun i => (PolyFn.const _).add (PolyFn.var.mul (.const _))
  have inf := independent_infinite p (by simpa [w] using a)
  have f := injective_pencil (orbitMap (matrixOf u)) _ (diagonal_orbit inj)
  obtain ⟨t,at',ht⟩ := inf.exists_notMem_finite f
  refine ⟨w t,at',?_⟩
  rw [show matrixOf (w t) = matrixOf u + t • diagonal d from rfl, orbit_linear]
  exact not_not.mp ht

theorem symmetry_bound (m : ℕ) : edDegree m ≤ 2^(2*m*m) := by
  obtain ⟨u,a,inj⟩ := exists_full_orbit m
  have h := subspace_bound a (orbitSlice (matrixOf u)) (fun _ => mem_orbitSlice)
  rwa [orbitSlice_dimension inj] at h

theorem rank_four_symmetry : edDegree 4 ≤ 4294967296 := symmetry_bound 4

/-- Two of the recorded moduli suffice, conditional on the bundle
identity and the residues of the four integrals. -/
theorem rank_four_from_two_residues (b₁ b₂ b₃ b₄ : ℤ)
    (identity : (edDegree 4 : ℤ) = 16 - (b₄ - 4*b₃ + 48*b₂ - 1216*b₁))
    (a : BundleResidues 100000007 b₁ b₂ b₃ b₄)
    (b : BundleResidues 200000033 b₁ b₂ b₃ b₄) :
    GenericCount 4 31392 := by
  have h := Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨degree_mod a identity,degree_mod b identity⟩
  have lcm : Nat.lcm 100000007 200000033 = 20000004700000231 := by decide
  have u := rank_four_symmetry
  rw [lcm,Nat.ModEq,Nat.mod_eq_of_lt (by omega : edDegree 4 < 20000004700000231)] at h
  exact generic_iff_degree.mpr h

end SP03
end

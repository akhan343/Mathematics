module
public import SP03.MatchingBlock
public import SP03.SteinGraph

/-! Openness and algebraic transfer of nonsingular points at diagonal data. -/
@[expose] public section
noncomputable section
namespace SP03.Matching
open Matrix
variable {m n : ℕ}

open Filter Topology

theorem nonsingular_iff (U X : ComplexMat m) :
    Function.Injective (linOp U X) ↔ LinearMap.det (linOp U X) ≠ 0 := by
  rw [← LinearMap.ker_eq_bot,← LinearMap.isUnit_iff_ker_eq_bot,
    LinearMap.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]

theorem jacobian_continuous (m : ℕ) : Continuous
    (fun p : ComplexMat m × ComplexMat m => LinearMap.det (linOp p.1 p.2)) := by
  let b := Matrix.stdBasis ℂ (Idx m) (Idx m)
  simp_rw [← LinearMap.det_toMatrix b]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [LinearMap.toMatrix_apply]
  apply (b.coord i).continuous_of_finiteDimensional.comp
    (f:=fun p : ComplexMat m × ComplexMat m => linOp p.1 p.2 (b j))
  change Continuous fun p : ComplexMat m × ComplexMat m => linMat p.1 p.2 (b j)
  unfold linMat altPart symPart normalPart
  fun_prop

theorem near_regular {T : Type} [TopologicalSpace T] {t : T} {U X : T → ComplexMat m}
    (u : ContinuousAt U t) (x : ContinuousAt X t) (h : Function.Injective (linOp (U t) (X t))) :
    ∀ᶠ v in 𝓝 t, Function.Injective (linOp (U v) (X v)) := by
  simp_rw [nonsingular_iff] at h ⊢
  exact ((jacobian_continuous m).continuousAt.comp (u.prodMk_nhds x)).eventually
    (isOpen_ne.eventually_mem h)

theorem transfer (f : ℂ ≃+* ℂ) {d e : Idx m → ℂ} (a : ∀ i, f (d i)=e i)
    {X : ComplexMat m} (g : Good d X) : Good e (X.map f) := by
  let R := f.toRingHom.mapMatrix (m:=Idx m)
  have j : R (std m ℂ) = std m ℂ := Matrix.ext (map_std f.toRingHom)
  have l : R (diagonal d) = diagonal e := by
    change (diagonal d).map f = _
    rw [diagonal_map (map_zero f),funext a]
  have t (A : ComplexMat m) : R Aᵀ=(R A)ᵀ := rfl
  change Good e (R X)
  obtain ⟨sp,k⟩ := polynomial_system.mp g.1
  refine ⟨polynomial_system.mpr ⟨?_,?_⟩,?_⟩
  · simpa only [Sp,map_mul,t,j] using congrArg R (show Xᵀ * std m ℂ * X = _ from sp)
  · unfold skew residual at k ⊢
    simpa only [t,map_mul,map_neg,map_sub,l,j] using congrArg R k
  · rw [injective_iff_map_eq_zero]
    intro H h
    let B := H.map f.symm
    have b : R B=H := Matrix.ext fun i j => f.apply_symm_apply _
    have c : R (linMat (diagonal d) X B)=0 := by
      simp only [linMat,altPart,symPart,normalPart,map_mul,map_add,map_sub,t,l,b,j]
      exact h
    have z : linOp (diagonal d) X B = 0 :=
      Matrix.map_injective f.injective (c.trans (map_zero R).symm)
    rw [← b,g.2 (z.trans (map_zero _).symm),map_zero]

theorem dense_data {ι : Type} [Finite ι] {x y : ι → ℂ} (a : AlgebraicIndependent ℚ x)
    (k : ∀ δ : Derivation ℚ ℂ ℂ, (∀ i, δ (y i)=0) → ∀ i, δ (x i)=0) :
    AlgebraicIndependent ℚ y := by
  obtain ⟨L,_,s⟩ := Stein.swap_section a k
  apply Series.free_independent
  intro r
  obtain ⟨v,e⟩ := s r
  exact ⟨L v,congrFun e⟩

end SP03.Matching

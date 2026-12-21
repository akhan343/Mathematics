module
public import SP03.PolarRows
public import Mathlib.Tactic.NormNum.Prime

/-! The SP-03 homogeneous rows. The final rank-two theorem has just a
finite-field input with specific data. -/
@[expose] public section
noncomputable section
namespace SP03.Projective
open Matrix Module
variable {m b : ℕ} {R S : Type} [CommRing R] [CommRing S]

abbrev OrbitRow (m : ℕ) := Bool × Fin m × Fin m

def gen (R : Type) [CommRing R] (i j : Fin m) : Mat m R :=
  let B : Matrix (Fin m) (Fin m) R := single i j 1
  fromBlocks (B-Bᵀ) (B+Bᵀ) (-(B+Bᵀ)) (B-Bᵀ)

def orbitEntry (U : Mat m R) (i : OrbitRow m) : Mat m R :=
  if i.1 then gen R i.2.1 i.2.2 * U else U * gen R i.2.1 i.2.2

def ORows (U : Mat m R) : Matrix (OrbitRow m) (HIndex m) R :=
  Matrix.of fun i j => match j with
  | none => 0
  | some k => orbitEntry U i k.1 k.2

def allRows (m : ℕ) :=
  stack (QRows (symbols m)) (stack (times (σ:=HIndex m) (ORows (symbols m)))
    (exchange id (Prod.swap : HIndex m × HIndex m → _)))

theorem map_gen (f : R →+* S) (i j : Fin m) : (gen R i j).map f = gen S i j := by
  ext k l
  rcases k with k|k <;> rcases l with l|l <;>
    simp [gen,Matrix.single_apply,apply_ite f]

theorem map_orbit (f : R →+* S) (U : Mat m R) (i : OrbitRow m) :
    (orbitEntry U i).map f = orbitEntry (U.map f) i := by
  unfold orbitEntry
  split <;> rw [Matrix.map_mul,map_gen]

theorem orbitEntry_zero {U Y : ComplexMat m} (mem : Y ∈ orbitSlice U) (i : OrbitRow m) :
    pairing Y (orbitEntry U i) = 0 := by
  have g (B : Parameters m) : pairing Y (orbitMap U B) = 0 :=
    DFunLike.congr_fun (LinearMap.mem_ker.mp mem) B
  let D : OrbitBlock m := single i.2.1 i.2.2 1
  have z : generator (0 : OrbitBlock m) = 0 := by simp [generator,fromBlocks_zero]
  unfold orbitEntry
  split
  · have h : pairing Y (generator D * U + U * generator 0) = 0 := g (D,0)
    rw [z,mul_zero,add_zero] at h
    exact h
  · have h : pairing Y (generator 0 * U + U * generator D) = 0 := g (0,D)
    rw [z,zero_mul,zero_add] at h
    exact h

theorem eval_ORows (u : Coords m) (i : OrbitRow m) (x : HVec m ℂ) :
    ∑ j, integerEval u (ORows (symbols m) i j) * x j =
      pairing (mat x) (orbitEntry (matrixOf u) i) := by
  have h (k : Entry m) :
      integerEval u (ORows (symbols m) i (some k)) = orbitEntry (matrixOf u) i k.1 k.2 := by
    change ((orbitEntry (symbols m) i).map (integerEval u)) k.1 k.2 = _
    rw [map_orbit,symbol_map]
  rw [Fintype.sum_option]
  simp only [h,show ORows (symbols m) i none = 0 from rfl,map_zero,zero_mul,zero_add,
    Fintype.sum_prod_type,pairing,trace,diag_apply,Matrix.mul_apply,transpose_apply,mat,of_apply]
  rw [Finset.sum_comm]
  simp_rw [mul_comm]

theorem vanishes_O {I : Type} (u : Coords m) (z : HIndex m → I → ℂ)
    (mem : ∀ i, mat (fun a => z a i) ∈ orbitSlice (matrixOf u)) :
    Vanishes (integerEval u) (ORows (symbols m)) z := by
  intro r
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact (eval_ORows u r (fun a => z a i)).trans (orbitEntry_zero (mem i) r)

theorem vanishes_all {I : Type} (u : Coords m) (z : HIndex m → I → ℂ)
    (valid : ∀ i r, quad (matrixOf u) r (fun a => z a i) (fun a => z a i) = 0)
    (mem : ∀ i, mat (fun a => z a i) ∈ orbitSlice (matrixOf u)) :
    Vanishes (integerEval u) (allRows m) (tensor z z) := by
  refine stack_zero (vanishes_Q u z valid)
    (stack_zero (times_zero (vanishes_O u z mem) z) ?_)
  apply exchange_zero
  exact fun _ => mul_comm _ _

theorem bound_with_points {K : Type} [Field K] {u : Coords m}
    (a : AlgebraicIndependent ℚ u) (y : Fin b → ComplexMat m)
    (sy : Separated fun k i => flat (y i) k)
    (valid : ∀ i r, quad (matrixOf u) r (homogenize 0 (y i)) (homogenize 0 (y i)) = 0)
    (mem : ∀ i, y i ∈ orbitSlice (matrixOf u))
    {ψ : ZData m →+* K} (sur : Function.Surjective ψ)
    {j l : HIndex m} {k : ℕ} (test : TwoRanks ψ (allRows m) j l k) :
    edDegree m + b ≤ k := by
  obtain ⟨e⟩ := independent_count a
  let x i := (e.symm i).val
  have c (i) : critical (matrixOf u) (x i) := (e.symm i).property
  have sep := joined_separated (x:=x) (Subtype.val_injective.comp e.symm.injective) sy
  have left (i) : (fun a => joined x y a (.inl i)) = homogenize 1 (x i) := by
    funext a; cases a <;> rfl
  have right (i) : (fun a => joined x y a (.inr i)) = homogenize 0 (y i) := by
    funext a; cases a <;> rfl
  have rel : Vanishes (integerEval u) (allRows m) (tensor (joined x y) (joined x y)) := by
    apply vanishes_all
    · rintro (i|i) j
      · rw [left]; exact quad_critical (c i) _
      · rw [right]; exact valid i _
    · rintro (i|i)
      · rw [left]; exact mem_orbitSlice (c i)
      · rw [right]; exact mem i
  simpa using projective_bound sep (integerEval_injective a) sur rel test

/-- Exact arithmetic input for the rank-two calculation. The first
eight columns of the slice constraints are pivot columns, so the first
free coordinate is row three column one in one-based indexing. -/
def testData : Mat 2 (ZMod 1009) :=
  fromBlocks !![779,213;822,16] !![689,717;485,113]
    !![51,450;287,423] !![586,970;330,967]

def residue : ZData 2 →+* ZMod 1009 :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) (fun i => testData i.1 i.2)

local instance : Fact (Nat.Prime 1009) := ⟨by norm_num⟩

def RankTwoTest : Prop :=
  TwoRanks residue (allRows 2) none (some (.inr 0,.inl 0)) 32

theorem rank_two_of_finite (test : RankTwoTest) : GenericCount 2 24 := by
  obtain ⟨u,a,y,sy,h⟩ := Boundary.eight_independent
  have sur : Function.Surjective residue := by
    intro v
    exact ⟨(v.val : ZData 2),by rw [map_natCast,ZMod.natCast_zmod_val]⟩
  have r := bound_with_points a y sy (fun i => quad_infinity (h i)) (fun i => (h i).1)
    sur (show TwoRanks residue (allRows 2) none (some (.inr 0,.inl 0)) 32 from test)
  exact generic_iff_degree.mpr (le_antisymm (by omega) rank_two_lower)

end SP03.Projective
end

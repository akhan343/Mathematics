module
public import SP03.PrimeQuotient
public import SP03.GenericRanks

/-! A finite residue-field test. Witnesses for the radical inclusions,
the inverse Jacobian determinant and the quotient dimension may all
be calculated in the same finite characteristic. -/
@[expose] public section
noncomputable section
namespace SP03.PrimeFiber
open Matrix PrimeLift MvPolynomial
variable {m : ℕ} {K : Type} [Field K]


open Module
variable {L : Type} [Field L] {ι : Type}

/-- Boundary equations evaluated at the test datum, before choosing any extension. -/
def initial (U : Mat m K) (q : Relation m) := test q (constMat U) 0 (generic m K)

def Cuts (U : Mat m K) (q : ι → Relation m) : Prop :=
  (∀ i, Valid (q i)) ∧
    ∀ j, X j ∈ (Ideal.span (Set.range fun i => initial U (q i))).radical

theorem clear_of_cuts (φ : K →+* L) {U : Mat m K} {q : ι → Relation m}
    (h : Cuts U q) : Clear (φ.mapMatrix U) := by
  intro Y b
  let f := eval₂Hom φ (entries Y)
  have l : Ideal.span (Set.range fun i => initial U (q i)) ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change f (initial U (q i)) = 0
    rw [initial,test_map,show f.mapMatrix (constMat U)=_ from sub_const Y φ U,map_zero,
      show f.mapMatrix (generic m K)=Y from sub_generic Y φ]
    exact b _ (h.1 i)
  ext i j
  obtain ⟨n,e⟩ := h.2 (i,j)
  have z : f ((X (i,j))^n) = 0 := l e
  rw [map_pow] at z
  exact (eval₂Hom_X' φ (entries Y) (i,j)).symm.trans (eq_zero_of_pow_eq_zero z)

variable {p : ℕ} [Fact p.Prime]

theorem finite_test [Finite K] [CharP K p] {U : Mat m K} {q : ι → Relation m}
    (c : Cuts U q) (j : UnitJac U) :
    GenericCount m (finrank K (AlgebraAt U)) := by
  let := closed p
  let := characteristic p
  let := (ZMod.castHom (dvd_refl p) K).toAlgebra
  let := (ZMod.castHom (dvd_refl p) (k p)).toAlgebra
  let : Module.Finite (ZMod p) K := Module.Finite.of_finite
  let f := (IsAlgClosed.lift : K →ₐ[ZMod p] k p).toRingHom
  exact generic_iff_degree.mpr (quotient_degree f (clear_of_cuts f c) j).symm

open Window

theorem quadratic_rows (U : Mat m K) (d : ℕ) (i : Entry m) :
    equations U i ∈ words (Entry m) K (d+2) := by
  let V := words (Entry m) K
  have k₀ : V 2 ≤ V (d+2) := increasing _ (by omega : 2 ≤ d+2)
  apply k₀
  have j : -Matrix.J (Fin m) (Pol m K) =
      C.mapMatrix (-Matrix.J (Fin m) K) := by
    rw [map_neg,RingHom.mapMatrix_apply,Matrix.map_J]
  unfold equations eqs
  simp only [j,Matrix.add_apply,Matrix.sub_apply,Matrix.transpose_apply,
    Matrix.mul_apply,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.of_apply,constMat,generic]
  refine (V 2).add_mem ((V 2).sub_mem ?_ (const_mem _ _)) ((V 2).add_mem ?_ ?_)
  · refine Submodule.sum_mem _ (fun j _ => ?_)
    rw [mul_comm]
    exact times (Submodule.sum_mem _ (fun l _ => mul_const (var_mem _) _)) _
  all_goals
    refine Submodule.sum_mem _ (fun j _ => mul_const (Submodule.sum_mem _ (fun l _ => ?_)) _)
    rw [mul_comm]
    exact times ((V 1).sub_mem (const_mem _ _) (var_mem _)) _

theorem rank_test [Finite K] [CharP K p] {U : Mat m K} {q : ι → Relation m}
    (c : Cuts U q) (j : UnitJac U) {d h n : ℕ}
    (a : increment (equations U) (d+1) h = n)
    (b : increment (equations U) d (h+1) = n) : GenericCount m n := by
  have e := (sound (quadratic_rows U d) (a.trans b.symm)).2.trans b
  exact e ▸ finite_test (p:=p) c j

theorem four_test [Finite K] [CharP K p] {U : Mat 4 K} {q : ι → Relation 4}
    (c : Cuts U q) (j : UnitJac U) (e : finrank K (AlgebraAt U) = 31392) :
    GenericCount 4 31392 ∧ ¬ (∀ m, 1 ≤ m → GenericCount m (prediction m)) := by
  have a := finite_test (p:=p) c j
  rw [e] at a
  exact ⟨a,incompatible a⟩

end SP03.PrimeFiber

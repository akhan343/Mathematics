module
public import SP03.CentralDifferential
public import SP03.SeriesData

/-! Reciprocity of derivations on arbitrary Hahn-field central branches. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}


def push (f : F ≃+* ℂ) (D : Derivation ℚ F F) : Derivation ℚ ℂ ℂ where
  toLinearMap :=
    { toFun := fun z => f (D (f.symm z))
      map_add' := by intros; simp
      map_smul' := by
        intro r z
        have t : D (r:F)=0 := by simpa using D.map_algebraMap r
        simp [Rat.smul_def,Derivation.leibniz,t] }
  map_one_eq_zero' := by simp
  leibniz' := by intros; simp [Derivation.leibniz]

theorem md_push (f : F ≃+* ℂ) (D : Derivation ℚ F F) (Z : Mat m F) :
    md (push f D) (f.mapMatrix Z) = f.mapMatrix (md D Z) := by
  ext i j : 1
  change f (D (f.symm (f (Z i j)))) = _
  rw [RingEquiv.symm_apply_apply]
  rfl

theorem pair_map (f : F ≃+* ℂ) (U Z : Mat m F) :
    pairing (f.mapMatrix U) (f.mapMatrix Z) = f (pairing U Z) := by
  simp [pairing,trace,Matrix.mul_apply]

theorem reciprocity (h : central (f.mapMatrix U) (f.mapMatrix Z))
    (D E : Derivation ℚ F F) :
    pairing (md D Z) (md E U) = pairing (md D U) (md E Z) := by
  have g := reciprocal_derivatives h (push f D) (push f E)
  simp only [md_push,pair_map,f.injective.eq_iff] at g
  exact g

theorem low_diff (a : ℂ) (δ : Derivation ℚ ℂ ℂ) (l : low q Z) :
    low q (md (differentiate a δ) Z) := by
  intro i j r h
  change (differentiate a δ (Z i j)).coeff r=0
  rw [coeff_diff,l i j r h,map_zero,mul_zero,add_zero]

theorem pair_part (l : low q Z) (h : low 0 V) :
    (pairing Z V).coeff q = pairing (part q Z) (part 0 V) := by
  rw [pairing,pairing,← part_transpose,← right_part l.tr h]
  simp only [trace,diag_apply,HahnSeries.coeff_sum]
  rfl

theorem pair_part' (l : low 0 V) (h : low q Z) :
    (pairing V Z).coeff q = pairing (part 0 V) (part q Z) := by
  rw [pairing,pairing,← part_transpose,← left_part l.tr h]
  simp only [trace,diag_apply,HahnSeries.coeff_sum]
  rfl

theorem euler_part (Z : Mat m F) (q : ℚ) :
    part q (md (differentiate 1 0) Z) = (q:ℂ) • part q Z := by
  ext i j
  simp [part,md,coeff_diff]

theorem constant_diff (a : ℂ) (δ : Derivation ℚ ℂ ℂ) (V : Mat m F) :
    part 0 (md (differentiate a δ) V)=md δ (part 0 V) := by
  ext i j
  simp [part,md,coeff_diff]

theorem perpendicular (h : central (f.mapMatrix U) (f.mapMatrix Z))
    (l : low q Z) (k : q ≠ 0) (b : low 0 U)
    (δ : Derivation ℚ ℂ ℂ) :
    pairing (part q Z) (md δ (part 0 U))=0 := by
  have t := congrArg (fun x : F => x.coeff q) (reciprocity h (differentiate 1 0)
    (differentiate 0 δ))
  rw [pair_part (low_diff _ _ l) (low_diff _ _ b),
    pair_part' (low_diff _ _ b) (low_diff _ _ l),constant_diff,euler_part,euler_part] at t
  simpa [pairing,transpose_smul,Matrix.smul_mul,trace_smul,k] using t

theorem zero_diagonal {d : Idx m → ℂ} (a : AlgebraicIndependent ℚ d)
    (h : central (f.mapMatrix U) (f.mapMatrix Z))
    (l : low q Z) (k : q ≠ 0) (b : over (diagonal d) U)
    (i : Idx m) : part q Z i i=0 := by
  obtain ⟨δ,w⟩ := independent_free a (fun j => if j=i then 1 else 0)
  have w' : md δ (diagonal d)=Matrix.single i i 1 := by
    ext j k
    by_cases e : j=k
    · subst k
      simp [md,w,Matrix.single_apply,eq_comm]
    simp [md,diagonal_apply_ne _ e,Matrix.single_apply]
    grind
  have t := perpendicular h l k b.1 δ
  rwa [b.2,w',pairing,trace_mul_comm,trace_single_mul,one_smul,transpose_apply] at t

end Pole

end SP03.Series.Gauge.Plane
end


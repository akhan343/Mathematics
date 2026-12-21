module
public import SP03.CentreOpen
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.Algebra.Polynomial.Lifts

/-! Every central coordinate is algebraic over the data field, and
the squared distance separates the entire central locus. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Polynomial
variable {m : ℕ} {U Z Y : ComplexMat m}

theorem centre_value_injective (a : AlgebraicIndependent ℚ (flat U))
    (c : central U Z) (b : central U Y) (e : value U Z=value U Y) : Z=Y := by
  ext i j
  obtain ⟨d,h⟩ := independent_free a (flat (single i j 1))
  have k : md d U=single i j 1 := Matrix.ext fun s t => h (s,t)
  have l := congrArg d e
  rw [central_envelope c,central_envelope b,k,mul_right_inj' (by norm_num : (2:ℂ) ≠ 0),
    pairing,pairing,trace_mul_comm,trace_mul_comm _ (single _ _ _),trace_single_mul,
    trace_single_mul,one_smul,one_smul,transpose_apply,transpose_apply,Matrix.sub_apply,
    Matrix.sub_apply] at l
  simpa using l

theorem central_algebraic_adjoin (a : AlgebraicIndependent ℚ (flat U))
    (c : central U Z) (i j : Idx m) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range (flat U))) (Z i j) := by
  by_contra n
  have b := (a.option_iff_transcendental (Z i j)).mpr n
  obtain ⟨d,h⟩ := independent_free b (fun t => t.elim 1 (fun _ => 0))
  have k : md d U=0 := Matrix.ext fun s t => h (some (s,t))
  have l := central_constant a c d (by rw [k]; constructor <;> simp)
  have w : d (Z i j) = 1 := h none
  exact one_ne_zero (w.symm.trans (congrArg (fun M => M i j) l))

variable {K : Type} [Field K] [CharZero K]

theorem central_algebraic [Algebra K ℂ] (a : AlgebraicIndependent ℚ (flat U)) (c : central U Z)
    (k : ∀ i, flat U i ∈ Set.range (algebraMap K ℂ)) (i j : Idx m) :
    IsAlgebraic K (Z i j) := by
  let R := Algebra.adjoin ℚ (Set.range (flat U))
  have fixed (x : ℂ) (h : x ∈ R) : x ∈ Set.range (algebraMap K ℂ) := by
    induction h using Algebra.adjoin_induction with
    | mem _ w => obtain ⟨l,rfl⟩ := w; exact k l
    | algebraMap r => exact ⟨algebraMap ℚ K r,(IsScalarTower.algebraMap_apply ℚ K ℂ r).symm⟩
    | add _ _ _ _ e g =>
      obtain ⟨s,rfl⟩ := e
      obtain ⟨t,rfl⟩ := g
      exact ⟨s+t,map_add _ _ _⟩
    | mul _ _ _ _ e g =>
      obtain ⟨s,rfl⟩ := e
      obtain ⟨t,rfl⟩ := g
      exact ⟨s*t,map_mul _ _ _⟩
  obtain ⟨p,hp,e⟩ := central_algebraic_adjoin a c i j
  let f := algebraMap R ℂ
  have h : p.map f ∈ lifts (algebraMap K ℂ) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact fixed _ (p.coeff n).property
  obtain ⟨q,hq⟩ := (lifts_iff_set_range _).mp h
  have nz : p.map f ≠ 0 := by
    have i : Function.Injective f := fun _ _ e => Subtype.ext e
    exact fun w => hp (Polynomial.map_injective f i (by rw [Polynomial.map_zero]; exact w))
  refine ⟨q,fun z => nz (by rw [← hq,z,Polynomial.map_zero]),?_⟩
  rw [Polynomial.aeval_def,← Polynomial.eval_map,hq,Polynomial.eval_map]
  exact e

def sideField (A B : Mat m K) :=
  Bᵀ*std m K*B=0 ∧ skew (residual A B)

theorem side_change (f : K →+* ℂ) (A B : Mat m K) :
    side (f.mapMatrix A) (f.mapMatrix B) ↔ sideField A B := by
  have s : f.mapMatrix (std m K)=std m ℂ := by
    rw [std_blocks,std_blocks]
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> simp [Matrix.one_apply,apply_ite f]
  have t (A : Mat m K) : f.mapMatrix Aᵀ=(f.mapMatrix A)ᵀ := rfl
  rw [central_side_eq,sideField]
  conv => rhs; lhs; rw [← (lift_inj m f).eq_iff]
  simp only [skew,residual]
  conv => rhs; rhs; rw [← (lift_inj m f).eq_iff]
  simp only [map_mul,map_sub,map_zero,map_neg,s,t]

theorem value_change (f : K →+* ℂ) (A B : Mat m K) :
    f (value A B)=value (f.mapMatrix A) (f.mapMatrix B) := by
  simp only [value,pairing,trace,diag_apply,Matrix.mul_apply,transpose_apply,Matrix.sub_apply,
    map_sum,map_mul,map_sub,RingHom.mapMatrix_apply,Matrix.map_apply]

theorem change_centre (A B : Mat m K) (f g : K →+* ℂ)
    (h : central (f.mapMatrix A) (f.mapMatrix B)) : central (g.mapMatrix A) (g.mapMatrix B) :=
  ⟨(side_change g A B).mpr ((side_change f A B).mp h.1),
    (side_change g Aᵀ Bᵀ).mpr ((side_change f Aᵀ Bᵀ).mp h.2)⟩

end SP03.Series
end

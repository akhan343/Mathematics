module
public import SP03.DataPart
public import SP03.Irreducible

/-! The envelope identity for either problem recovers every entry
by implicit differentiation of a single simple root. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Polynomial
variable {m r : ℕ} {U Z : ComplexMat m}

def HasEnvelope (U Z : ComplexMat m) : Prop :=
  ∀ (D : Derivation ℚ ℂ ℂ) (i : Entry m), md D U=single i.1 i.2 1 →
    D (value U Z) = -(2 * (Z-U) i.1 i.2)

theorem central_hasEnvelope (c : central U Z) : HasEnvelope U Z := by
  intro D i h
  rw [central_envelope c,h,pairing,trace_mul_comm,trace_single_mul,one_smul,transpose_apply,
    Matrix.sub_apply,Matrix.sub_apply]
  ring

theorem recovery_entry (a : AlgebraicIndependent ℚ (flat U))
    (φ : DataField m →+* ℂ) (g : ∀ i, φ (dataVar m i)=flat U i)
    (c : HasEnvelope U Z) {p : Polynomial (DataField m)} (s : p.Separable)
    (e : p.eval₂ φ (value U Z) = 0) (i : Entry m) :
    flat Z i = φ (dataVar m i) + (partT i p).eval₂ φ (value U Z) /
      (2 * (derivative p).eval₂ φ (value U Z)) := by
  have n := s.eval₂_derivative_ne_zero φ e
  obtain ⟨D,hD⟩ := independent_free a (flat (single i.1 i.2 1))
  have k : md D U=single i.1 i.2 1 := Matrix.ext fun u v => hD (u,v)
  have t := congrArg D e
  rw [chain_data φ g D i k,c D i k,Matrix.sub_apply,map_zero] at t
  rw [g,← sub_eq_iff_eq_add',eq_div_iff (mul_ne_zero (by norm_num) n)]
  unfold flat
  linear_combination -t

theorem recovered_original (a : AlgebraicIndependent ℚ (flat U))
    (φ : DataField m →+* ℂ) (g : ∀ i, φ (dataVar m i)=flat U i)
    (c : critical U Z) (i : Entry m) :
    flat Z i = φ (dataVar m i) +
      (partT i (distanceEliminant m)).eval₂ φ (value U Z) /
      (2 * (derivative (distanceEliminant m)).eval₂ φ (value U Z)) := by
  apply recovery_entry a φ g (fun D j => value_partial c D j.1 j.2)
    (eliminant_irreducible m).separable
  rw [← eval_map]
  exact value_root φ g c (eliminant_identity m)

def rootMatrix (p : Polynomial (DataField m)) [Fact (Irreducible p)] :
    Mat m (AdjoinRoot p) :=
  of fun i j => AdjoinRoot.of p (dataVar m (i,j)) +
    AdjoinRoot.mk p (partT (i,j) p) / (2 * AdjoinRoot.mk p (derivative p))

theorem root_nonzero (p : Polynomial (DataField m)) [k : Fact (Irreducible p)] :
    AdjoinRoot.mk p (derivative p) ≠ 0 := by
  rw [← AdjoinRoot.aeval_eq]
  apply k.out.separable.aeval_derivative_ne_zero
  rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]

theorem recovered_central (p : Polynomial (DataField m)) [k : Fact (Irreducible p)]
    {X : Mat m (AdjoinRoot p)} (c : FieldCentre m r X)
    (w : value (overData m (AdjoinRoot p)) X = AdjoinRoot.root p) :
    X = rootMatrix p := by
  obtain ⟨V,a,_⟩ := witnesses m
  obtain ⟨φ,g⟩ := embed_data a
  let := φ.toAlgebra
  let := (AdjoinRoot.powerBasis k.out.ne_zero).finite
  let f : AdjoinRoot p →ₐ[DataField m] ℂ := IsAlgClosed.lift
  have : CharZero (AdjoinRoot p) := charZero_of_injective_algebraMap
    (algebraMap (DataField m) (AdjoinRoot p)).injective
  have o : overData m ℂ=V := Matrix.ext fun i j => g (i,j)
  have b := ((intoC f).mp c).1
  rw [o] at b
  let Y := f.toRingHom.mapMatrix X
  have v : f (AdjoinRoot.root p)=value V Y := by
    rw [← w]
    exact (value_change f.toRingHom _ _).trans (by rw [over_map,o])
  have fm (q : Polynomial (DataField m)) :
      f (AdjoinRoot.mk p q) = q.eval₂ φ (value V Y) := by
    rw [← AdjoinRoot.aeval_eq,← Polynomial.aeval_algHom_apply,Polynomial.aeval_def,← v]
    rfl
  have t : p.eval₂ φ (value V Y)=0 := by rw [← fm,AdjoinRoot.mk_self,map_zero]
  ext i j
  apply (show Function.Injective f from f.injective)
  have u : f (AdjoinRoot.of p (dataVar m (i,j))) = φ (dataVar m (i,j)) := f.commutes _
  rw [rootMatrix,of_apply,map_add,map_div₀,map_mul,map_ofNat,u,fm,fm]
  exact recovery_entry a φ g (central_hasEnvelope b) k.out.separable t (i,j)

end SP03.Series
end

module
public import SP03.Conjugacy
public import Mathlib.FieldTheory.Galois.Infinite

/-! The universal product of linear forms over all critical points descends
to the rational function field of the data.  Its indeterminates are a scalar
and an array of weights.  This keeps the weights free during descent. -/
@[expose] public section
noncomputable section
namespace SP03.Series.PoleVariation.CutProduct
open Matrix MvPolynomial
set_option maxHeartbeats 1600000
variable {m n : ℕ} {K L : Type} [Field K] [Field L]

abbrev Weights (m : ℕ) := Option (Entry m)

def form (Z : Mat m K) : MvPolynomial (Weights m) K :=
  X none + ∑ j : Idx m, ∑ i : Idx m, C (Z i j) * X (some (i,j))

def packet (Z : Fin n → Mat m K) : MvPolynomial (Weights m) K :=
  ∏ i, form (Z i)

theorem change (Z : Fin n → Mat m K) (f : K →+* L) :
    MvPolynomial.map f (packet Z) = packet (fun i => f.mapMatrix (Z i)) := by
  simp only [packet,form,map_prod,map_add,map_sum,map_mul,map_X,map_C,
    RingHom.mapMatrix_apply,Matrix.map_apply]

theorem change_to [CharZero K] [CharZero L]
    {V : Mat m K} {U : Mat m L} (f : K →+* L) (d : f.mapMatrix V = U)
    (e : Fin n ≃ {X // critical V X}) (e' : Fin n ≃ {X // critical U X}) :
    MvPolynomial.map f (packet fun i => (e i).val) = packet fun i => (e' i).val := by
  let t (i : Fin n) : Fin n := e'.symm ⟨f.mapMatrix (e i).val, by
    rw [← d]; exact (critical_embedding f V _).mp (e i).property⟩
  have a (i) : (e' (t i)).val = f.mapMatrix (e i).val :=
    congrArg Subtype.val (e'.apply_symm_apply _)
  have h : Function.Injective t := by
    intro i j k
    apply e.injective
    apply Subtype.ext
    apply Matrix.map_injective f.injective
    change f.mapMatrix (e i).val = f.mapMatrix (e j).val
    rw [← a, ← a, k]
  rw [change]
  apply Fintype.prod_equiv (Equiv.ofBijective t ⟨h,Finite.surjective_of_injective h⟩)
  exact fun i => congrArg form (a i).symm

theorem coord [Algebra (DataField m) ℂ] {U Z : ComplexMat m}
    (g : ∀ i, algebraMap (DataField m) ℂ (dataVar m i) = flat U i)
    (c : critical U Z) (i j : Idx m) : IsAlgebraic (DataField m) (Z i j) := by
  let φ := algebraMap (DataField m) ℂ
  let I := Ideal.span (Set.range (symbolicEquations m))
  have le : I ≤ RingHom.ker (specializeAt φ Z) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨l,rfl⟩
    exact specialize_zero φ g c l
  let f : GenericRing m →ₐ[DataField m] ℂ :=
    { Ideal.Quotient.lift I (specializeAt φ Z) (fun _ e => le e) with
      commutes' := fun x => by
        change specializeAt φ Z (C x) = φ x
        simp only [specializeAt,RingHom.comp_apply,map_C,eval_C] }
  let z : GenericRing m := Ideal.Quotient.mk _ (X (i,j))
  have t : f z = Z i j := by
    change specializeAt φ Z (X (i,j)) = Z i j
    simp only [specializeAt,RingHom.comp_apply,map_X,eval_X]
    rfl
  have := function_field_finite m
  rw [← t]
  exact ((IsIntegral.of_finite (DataField m) z).map f).isAlgebraic

theorem fixed [Algebra K L] [IsGalois K L] (Z : Fin n → Mat m L)
    (h : Function.Injective Z)
    (s : ∀ f : L ≃ₐ[K] L, ∀ i, ∃ j, f.toRingEquiv.toRingHom.mapMatrix (Z i) = Z j)
    (d : Weights m →₀ ℕ) :
    (packet Z).coeff d ∈ Set.range (algebraMap K L) := by
  classical
  rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
  intro f
  let u := f.toRingEquiv.toRingHom
  choose t b using s f
  have it : Function.Injective t := by
    intro i j w
    apply h
    apply Matrix.map_injective u.injective
    change u.mapMatrix (Z i) = u.mapMatrix (Z j)
    exact (b i).trans (by rw [w]; exact (b j).symm)
  let e := Equiv.ofBijective t ⟨it,Finite.surjective_of_injective it⟩
  have a : MvPolynomial.map u (packet Z) = packet Z := by
    rw [change]
    apply Fintype.prod_equiv e
    exact fun i => congrArg form (b i)
  exact (MvPolynomial.coeff_map u (packet Z) d).symm.trans
    (congrArg (fun p => p.coeff d) a)

theorem descend [Algebra (DataField m) ℂ] {U : ComplexMat m}
    (g : ∀ i, algebraMap (DataField m) ℂ (dataVar m i) = flat U i)
    (e : Fin n ≃ {X // critical U X}) (d : Weights m →₀ ℕ) :
    (packet fun i => (e i).val).coeff d ∈ Set.range (algebraMap (DataField m) ℂ) := by
  let K := DataField m
  let L := ↥(algebraicClosure K ℂ)
  let f := algebraMap L ℂ
  let B : Mat m L := of fun i j => algebraMap K L (dataVar m (i,j))
  let Z (i : Fin n) : Mat m L := of fun j k =>
    ⟨(e i).val j k, mem_algebraicClosure_iff.mpr (coord g (e i).property j k)⟩
  have fb : f.mapMatrix B = U := by
    ext i j
    exact (IsScalarTower.algebraMap_apply K L ℂ (dataVar m (i,j))).symm.trans (g (i,j))
  have fz (i) : f.mapMatrix (Z i) = (e i).val := rfl
  have inj : Function.Injective Z := fun i j h =>
    e.injective (Subtype.ext (by rw [← fz,← fz,h]))
  have st (w : L ≃ₐ[K] L) (i : Fin n) :
      ∃ j, w.toRingEquiv.toRingHom.mapMatrix (Z i) = Z j := by
    let t := f.comp w.toRingEquiv.toRingHom
    have tb : t.mapMatrix B = U := by
      rw [← fb]
      ext j k
      change f (w (algebraMap K L (dataVar m (j,k)))) = f (algebraMap K L (dataVar m (j,k)))
      rw [w.commutes]
    have ct : critical U (t.mapMatrix (Z i)) := by
      rw [← tb, ← critical_embedding, critical_embedding f, fb, fz]
      exact (e i).property
    obtain ⟨j,p⟩ := e.surjective ⟨_,ct⟩
    refine ⟨j, Matrix.map_injective f.injective ?_⟩
    change t.mapMatrix (Z i) = f.mapMatrix (Z j)
    rw [fz,p]
  obtain ⟨v,hv⟩ := fixed (K:=K) Z inj st d
  refine ⟨v,?_⟩
  change algebraMap K ℂ v = _
  rw [IsScalarTower.algebraMap_apply K L ℂ, hv]
  exact (MvPolynomial.coeff_map f (packet Z) d).symm.trans
    (congrArg (fun p => p.coeff d) (change Z f))

#print axioms descend
end SP03.Series.PoleVariation.CutProduct
end

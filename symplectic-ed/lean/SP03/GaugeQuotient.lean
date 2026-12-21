module
public import SP03.GaugeSimple
public import SP03.FunctionField

/-! Finite, ordinary quotient algebras over the symbolic data field.
The reciprocal variable removes the three exceptional determinants. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge
open Matrix
variable {m r : ℕ}

open MvPolynomial Module
variable {U : ComplexMat m}

theorem split_algebra (h : r ≤ m) (a : AlgebraicIndependent ℚ (flat U)) :
    Nonempty (CoordinateRing (rows (incl h ℂ) U) ≃ₐ[ℂ] (Fin (centreCount m r) → ℂ)) := by
  obtain ⟨e⟩ := exact_count h a
  exact product_algebra _ (simple a _) ((rootEquiv h U).trans e)

theorem complex_dimension (h : r ≤ m) (a : AlgebraicIndependent ℚ (flat U)) :
    finrank ℂ (CoordinateRing (rows (incl h ℂ) U)) = centreCount m r := by
  obtain ⟨e⟩ := split_algebra h a
  simpa using e.toLinearEquiv.finrank_eq

def inputs (m : ℕ) : Mat m (DataField m) := of fun i j => dataVar m (i,j)

def genericRows (h : r ≤ m) : Slot r → MvPolynomial (Slot r) (DataField m) :=
  let t := program ((std m (DataField m)).map C) ((inputs m).map C) ((incl h (DataField m)).map C)
    (C (2:DataField m)⁻¹) (read X true) (read X false)
  tuple (X none*t.1-1) t.2.1 t.2.2

theorem specialize (h : r ≤ m) (f : DataField m →+* ℂ)
    (b : ∀ i, f (dataVar m i)=flat U i) :
    (fun i => MvPolynomial.map f (genericRows h i))=rows (incl h ℂ) U := by
  let g := MvPolynomial.map (σ:=Slot r) f
  let t : Output r (MvPolynomial (Slot r) (DataField m)) :=
    program ((std m (DataField m)).map C) ((inputs m).map C) ((incl h (DataField m)).map C)
      (C (2:DataField m)⁻¹) (read X true) (read X false)
  have u : transport g t=assemble (incl h ℂ) U C X := by
    have w (d : Bool) : (read X d).map g=read X d := by
      ext
      simp [read,g]
    have j : ((std m (DataField m)).map C).map g = (std m ℂ).map C := by
      ext
      simp [g,map_std]
    have e : ((incl h (DataField m)).map C).map g = (incl h ℂ).map C := by
      ext
      simp [g,incl,apply_ite C,apply_ite (MvPolynomial.map f)]
    have v : ((inputs m).map C).map g=U.map C := by
      ext
      simp [g,inputs,b,flat]
    unfold t
    rw [map_program,w,w,j,e,v,assemble]
    simp [g,show f (2:DataField m)=2 from map_ofNat f 2]
  funext i
  change g (tuple (X none*t.1-1) t.2.1 t.2.2 i)=_
  rw [rows,← u]
  rcases i with _|⟨_|_,i,j⟩
  · simp [tuple,transport,g]
  · rfl
  · rfl

abbrev AlgebraOf (h : r ≤ m) :=
  MvPolynomial (Slot r) (DataField m) ⧸ Ideal.span (Set.range (genericRows h))

def dimension (h : r ≤ m) := finrank (DataField m) (AlgebraOf h)

theorem dimension_eq (h : r ≤ m) : dimension h=centreCount m r := by
  obtain ⟨V,a,_⟩ := witnesses m
  obtain ⟨f,b⟩ := embed_data a
  let := f.toAlgebra
  have k := extend_dimension (genericRows h)
  rw [RingHom.algebraMap_toAlgebra,specialize h f b] at k
  exact k.trans (complex_dimension h a)

theorem finite_algebra (h : r ≤ m) : Module.Finite (DataField m) (AlgebraOf h) :=
  Module.finite_of_finrank_pos ((centre_positive h).trans_eq (dimension_eq h).symm)

theorem slots (r : ℕ) : Fintype.card (Slot r)=2*r^2+1 := by
  unfold Slot
  rw [Fintype.card_option,size]

theorem symbolic (m d : ℕ) : GenericCount m d ↔
    d=∑ r : Fin (m+1), 2^(m-r.val)*dimension (Nat.le_of_lt_succ r.isLt) := by
  simp only [dimension_eq,generic_iff_degree,degree_centre,eq_comm]

theorem four_symbolic (d : ℕ) : GenericCount 4 d ↔
    d=80+4*dimension (show 2 ≤ 4 by decide)+2*dimension (show 3 ≤ 4 by decide)+
      dimension (show 4 ≤ 4 by decide) := by
  simp only [dimension_eq,rank_four_centres]

end SP03.Series.Gauge
end

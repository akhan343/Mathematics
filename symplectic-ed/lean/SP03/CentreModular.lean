module
public import SP03.CentreExistence

/-! Existence and completeness of a normalized representation over
a single irreducible polynomial. The coefficients are rational
functions in all entries of the datum. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Module Polynomial
variable {m r d : ℕ}

def OneCentre (m r d : ℕ) : Prop :=
  ∃ (p : Polynomial (DataField m)) (_ : Fact (Irreducible p)), p.natDegree=d ∧
    ∃ Z : Mat m (AdjoinRoot p), FieldCentre m r Z ∧
      value (overData m (AdjoinRoot p)) Z = AdjoinRoot.root p

theorem one_count (h : OneCentre m r d) : centreCount m r=d := by
  obtain ⟨p,i,rfl,Z,c,w⟩ := h
  let := i
  have k := i.out
  let := (AdjoinRoot.powerBasis k.ne_zero).finite
  have e := field_degree c
  rw [w,AdjoinRoot.minpoly_root k.ne_zero,natDegree_mul k.ne_zero (Polynomial.C_ne_zero.mpr
    (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr k.ne_zero))),natDegree_C,add_zero] at e
  exact e.symm

theorem adjoin_certificate {L : Type} [Field L] [Algebra (DataField m) L]
    [FiniteDimensional (DataField m) L] {Z : Mat m L} (c : FieldCentre m r Z)
    (a : finrank (DataField m) L=centreCount m r) : OneCentre m r (centreCount m r) := by
  let q := value (overData m L) Z
  let p := minpoly (DataField m) q
  let i : Fact (Irreducible p) := ⟨minpoly.irreducible (IsIntegral.of_finite _ _)⟩
  obtain ⟨e,v⟩ := present_of_degree q ((field_degree c).trans a.symm)
  let f := e.toAlgHom
  let Y := f.toRingHom.mapMatrix Z
  refine ⟨p,i,field_degree c,Y,?_,?_⟩
  · obtain ⟨U,u,_⟩ := witnesses m
    obtain ⟨φ,_⟩ := embed_data u
    let := φ.toAlgebra
    let := (AdjoinRoot.powerBasis i.out.ne_zero).finite
    let g : AdjoinRoot p →ₐ[DataField m] ℂ := IsAlgClosed.lift
    exact (intoC g).mpr ((intoC (g.comp f)).mp c)
  · have : CharZero L := charZero_of_injective_algebraMap (algebraMap (DataField m) L).injective
    have : CharZero (AdjoinRoot p) := charZero_of_injective_algebraMap
      (algebraMap (DataField m) (AdjoinRoot p)).injective
    have eq : f.toRingHom (value (overData m L) Z) =
        value (overData m (AdjoinRoot p)) Y := by
      rw [← over_map f]
      simp only [value,pairing,Y,trace,diag_apply,Matrix.mul_apply,transpose_apply,Matrix.sub_apply,
        map_sum,map_mul,map_sub,RingHom.mapMatrix_apply,Matrix.map_apply]
    exact eq.symm.trans v

theorem one_exists (h : r ≤ m) : OneCentre m r (centreCount m r) := by
  obtain ⟨U,a,_⟩ := witnesses m
  obtain ⟨φ,g⟩ := embed_data a
  let := φ.toAlgebra
  have k : overData m ℂ=U := Matrix.ext fun i j => g (i,j)
  obtain ⟨⟨Z,c,z⟩⟩ := centre_nonempty a h
  let S := entryField m Z
  let Y : Mat m S := of fun i j =>
    ⟨Z i j,IntermediateField.subset_adjoin _ _ ⟨(i,j),rfl⟩⟩
  have s : FieldCentre m r Y := by
    rw [intoC S.val,k]
    exact ⟨c,z⟩
  have l : FieldCentre m r Z := by
    rw [intoC (AlgHom.id _ ℂ),k]
    exact ⟨c,z⟩
  let fin : FiniteDimensional (DataField m) S := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro _ ⟨i,rfl⟩
    exact (central_algebraic a c (fun j => ⟨_,g j⟩) i.1 i.2).isIntegral
  exact adjoin_certificate s (entry_degree (by rwa [k]) (AlgHom.id _ ℂ) l)

theorem one_iff (h : r ≤ m) : centreCount m r=d ↔ OneCentre m r d :=
  ⟨fun w => w ▸ one_exists h,one_count⟩

theorem rank_four_reconstruction (d : ℕ) : GenericCount 4 d ↔
    ∃ a b c : ℕ, OneCentre 4 2 a ∧ OneCentre 4 3 b ∧ OneCentre 4 4 c ∧ d=80+4*a+2*b+c := by
  rw [rank_four_centres]
  constructor
  · exact fun e => ⟨_,_,_,one_exists (by decide),one_exists (by decide),one_exists (by decide),e⟩
  · rintro ⟨a,b,c,f,g,h,e⟩
    rwa [one_count f,one_count g,one_count h]

end SP03.Series
end

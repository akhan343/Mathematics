module
public import SP03.CutTransfer

/-! It suffices to contain one pure power of every coordinate over the prime field. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Cut
open Matrix Pencil
variable {m : ℕ} {d : Idx m → ℂ} {Y : ComplexMat m}
open PrimeFiber PrimeLift Compress
variable {R T : Type} [CommRing R] [CommRing T] {S : Set (Entry m)}


open MvPolynomial
variable {p n : ℕ} [Fact p.Prime] {A : Mat m ℤ}

def idealOf (S : Set (Entry m)) (U : Mat m R) : Ideal (PrimeFiber.Pol m R) :=
  let Z := PrimeFiber.generic m R
  let B := constMat U
  Ideal.span (Set.range (PrimeFiber.entries (quadratic Z)) ∪ Set.range (PrimeFiber.entries (quadratic Zᵀ)) ∪
    Set.range (PrimeFiber.entries (linear B Z)) ∪ Set.range (PrimeFiber.entries (linear Bᵀ Zᵀ)) ∪ X '' S)

def Powers (p n : ℕ) (S : Set (Entry m)) (A : Mat m ℤ) : Prop :=
  ∀ i, X i ^ n ∈ idealOf S (liftZ A (ZMod p))

theorem kill_span (f : R →+* T) {Z : Mat m T} {U : Mat m R}
    (g : Cone S (f.mapMatrix U) Z) :
    idealOf S U ≤ RingHom.ker (eval₂Hom f (PrimeFiber.entries Z)) := by
  let φ := eval₂Hom f (PrimeFiber.entries Z)
  have t (L : Mat m (PrimeFiber.Pol m R)) : φ.mapMatrix Lᵀ=(φ.mapMatrix L)ᵀ := rfl
  have z (L : Mat m (PrimeFiber.Pol m R)) (h : φ.mapMatrix L=0) :
      Set.range (PrimeFiber.entries L) ⊆ ↑(RingHom.ker φ) := by
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact congrArg (fun M => M i j) h
  have b : φ.mapMatrix (constMat U)=f.mapMatrix U := sub_const _ _ _
  have w : φ.mapMatrix (PrimeFiber.generic m R)=Z := sub_generic _ _
  apply Ideal.span_le.mpr
  refine Set.union_subset (Set.union_subset (Set.union_subset (Set.union_subset ?_ ?_) ?_) ?_) ?_
  · exact z _ (by rw [map_quad,w,g.square])
  · exact z _ (by rw [map_quad,t,w,g.dual])
  · exact z _ (by rw [map_lin,b,w,g.right])
  · exact z _ (by rw [map_lin,t,t,b,w,g.left])
  rintro _ ⟨i,h,rfl⟩
  exact (eval₂Hom_X' _ _ i).trans (g.marked _ _ h)

theorem powers_test (h : Powers p n S A) : Test p S A := by
  let := characteristic p
  let f := ZMod.castHom (dvd_refl p) (k p)
  intro Z g
  rw [← lift_map A f] at g
  ext i j
  have u : eval₂Hom f (PrimeFiber.entries Z) (X (i,j)^n)=0 := kill_span f g (h (i,j))
  rw [map_pow,eval₂Hom_X'] at u
  exact by_contra fun e => pow_ne_zero n e u

theorem specialize (h : Powers p n S A) (s : ∀ i j, (i,j)∉S → A i j=0)
    {D : ComplexMat m} (v : Sample S D) :
    Module.Finite ℂ (AlgebraAt D) ∧ GenericCount m (Module.finrank ℂ (AlgebraAt D)) := by
  obtain ⟨e,r⟩ := length (powers_test h) s v
  exact ⟨e,generic_iff_degree.mpr r.symm⟩

end SP03.Series.Gauge.Plane.Pole.Cut

module
public import SP03.SymPlacePrime

/-! A projective test for one prime-field fiber of the symmetric family. Relations
need only hold at algebraically independent symmetric data. This permits clearing
denominators valid on the symmetric family even if they vanish at the test datum. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place
open Matrix MvPolynomial PrimeFiber PrimeLift Module Series.Gauge.Plane.Pole
set_option maxHeartbeats 1500000

variable {p n : ℕ} [Fact p.Prime] {ι : Type}
variable {K L : Type} [Field K] [Field L]

def FamilyValid (q : Relation 4) : Prop :=
  ∀ x : Params, AlgebraicIndependent ℚ x → ∀ Y, critical (data x) Y →
    ∀ t : ℂ, t ≠ 0 → test q (data x) t (t • Y) = 0

def FamilyCuts (z : Label → K) (q : ι → Relation 4) : Prop :=
  (∀ i, FamilyValid (q i)) ∧
    ∀ j, X j ∈ (Ideal.span (Set.range fun i => initial (data z) (q i))).radical

theorem family_of_cuts {z : Label → K} {q : ι → Relation 4}
    (c : Cuts (data z) q) : FamilyCuts z q :=
  ⟨fun i x _ => c.1 i (data x),c.2⟩

theorem family_clear (φ : K →+* L) {z : Label → K} {q : ι → Relation 4}
    (h : FamilyCuts z q) {Y : Mat 4 L}
    (b : ∀ i, test (q i) (data (φ ∘ z)) 0 Y = 0) : Y = 0 := by
  let f := eval₂Hom φ (PrimeFiber.entries Y)
  have l : Ideal.span (Set.range fun i => initial (data z) (q i)) ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change f (initial (data z) (q i)) = 0
    rw [initial,test_map,show f.mapMatrix (constMat (data z))=_ from sub_const Y φ (data z),
      map_zero,show f.mapMatrix (generic 4 K)=Y from sub_generic Y φ,map_data]
    exact b i
  ext i j
  obtain ⟨d,e⟩ := h.2 (i,j)
  have t : f ((X (i,j))^d) = 0 := l e
  rw [map_pow] at t
  exact (eval₂Hom_X' φ (PrimeFiber.entries Y) (i,j)).symm.trans (eq_zero_of_pow_eq_zero t)

theorem family_bounded (e : ℂ_[p] ≃+* ℂ) (φ : K →+* k p)
    {z : Label → K} {y : Label → O p} (t : red p ∘ y = φ ∘ z)
    (a : AlgebraicIndependent ℚ (embed e ∘ y)) {q : ι → Relation 4}
    (c : FamilyCuts z q) : Bounded (embed e) (embed e ∘ y) := by
  intro Y h
  let X := e.symm.toRingHom.mapMatrix Y
  have j : e.toRingHom.mapMatrix X = Y := Matrix.ext fun _ _ => e.apply_symm_apply _
  have inj : Function.Injective (embed e) := e.injective.comp Subtype.val_injective
  by_cases v : X = 0
  · rw [v,map_zero] at j
    intro i l
    exact ⟨0,(map_zero _).trans (congrArg (fun M : ComplexMat 4 => M i l) j)⟩
  obtain ⟨i,l,H,n,w,r⟩ := normalize v
  by_cases b : ‖X i l‖ ≤ 1
  · let d : O p := ⟨X i l,(mem_iff _).mpr b⟩
    have s : (embed e).mapMatrix (d • H) = Y := by
      change e.toRingHom.mapMatrix ((inc p).mapMatrix (d • H)) = Y
      rw [scale_map,show inc p d = X i l from rfl,← r,j]
    exact fun i l => ⟨_,congrArg (fun M : ComplexMat 4 => M i l) s⟩
  have u : ‖(X i l)⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ (lt_of_not_ge b)
  let d : O p := ⟨(X i l)⁻¹,(mem_iff _).mpr u.le⟩
  have dn : d ≠ 0 := fun g => inv_ne_zero n (congrArg (inc p) g)
  have z₀ : red p d = 0 := (small d).mpr u
  have s : (inc p).mapMatrix H = inc p d • X := by
    change _ = (X i l)⁻¹ • X
    conv => rhs; arg 2; rw [r]
    rw [inv_smul_smul₀ n]
  have m : (embed e).mapMatrix H = embed e d • Y := by
    change e.toRingHom.mapMatrix ((inc p).mapMatrix H) = e.toRingHom (inc p d) • Y
    rw [s,scale_map,j]
  have g : (red p).mapMatrix H = 0 := by
    apply family_clear φ c
    intro j
    have v : test (q j) (data y) d H = 0 := by
      apply inj
      rw [test_map,map_data,map_zero,m]
      exact c.1 j _ a Y h _ ((map_ne_zero_iff _ inj).mpr dn)
    have k := congrArg (red p) v
    rwa [test_map,map_data,t,z₀,map_zero] at k
  have l : red p (H i l) = 0 := congrArg (fun M : Mat 4 (k p) => M i l) g
  rw [w,map_one] at l
  exact (one_ne_zero l).elim

/-- A single test datum suffices. Both rank and projective exclusions are over its
prime field, and the family identities are in characteristic zero. -/
theorem one_prime (odd : (8 : ZMod p) ≠ 0) {z : Label → ZMod p}
    {q : ι → Relation 4} (free : FamilyCuts z q) (rank : RankAtMost (data z) 3652) :
    GenericCount 4 31392 := by
  let := characteristic p
  let φ := ZMod.castHom (dvd_refl p) (k p)
  obtain ⟨e⟩ := complex_iso p
  obtain ⟨y,t,a⟩ := independent_lift e φ z
  exact (exact_iff_joint a).mpr (prime_transfer e φ odd t a (family_bounded e φ t a free) rank)

#print axioms family_bounded
#print axioms one_prime

end SP03.SymmetricCut.Place
end

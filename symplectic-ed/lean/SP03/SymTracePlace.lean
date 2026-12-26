module
public import SP03.SymTracePlaceLeading
public import SP03.SymRankResult

/-! The marked one-prime transfer with a trace condition on actual poles.
The conditional result lists the two affine checks, the moment law for
normalized poles and the projective exclusion separately. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.TracePole
open Matrix Module PrimeFiber PrimeLift Series.Gauge.Plane.Pole
set_option maxHeartbeats 1600000

variable {p m : ℕ} [Fact p.Prime]

theorem impossible {D : Mat m (k p)} (two : IsUnit (2 : k p)) (law : Law D)
    (clear : Exclusion D) {U Z : Mat m (O p)} {t : O p} {X : Mat m ℂ_[p]}
    (d : (red p).mapMatrix U = D) (h : Normalized U Z t X) : False := by
  obtain ⟨l,r⟩ := leading_both h
  have b := leading_orbit two h
  rw [d] at b
  have z := clear _ l r b (law U Z t X d h)
  obtain ⟨i,j,g⟩ := h.unit
  have n : red p (Z i j) = 0 := congrArg (fun Y : Mat m (k p) => Y i j) z
  rw [g,map_one] at n
  exact one_ne_zero n

/-- Normalizing any nonintegral entry of largest norm would produce
a nonzero residue matrix of the excluded kind. -/
theorem integral {D : Mat m (k p)} (two : IsUnit (2 : k p)) (law : Law D)
    (clear : Exclusion D) {U : Mat m (O p)} (d : (red p).mapMatrix U = D)
    {X : Mat m ℂ_[p]} (c : eqs ((inc p).mapMatrix U) X = 0) :
    ∃ Z : Mat m (O p), (inc p).mapMatrix Z = X := by
  by_cases zero : X = 0
  · exact ⟨0,(map_zero _).trans zero.symm⟩
  obtain ⟨i,j,H,z,w,h⟩ := normalize zero
  by_cases b : ‖X i j‖ ≤ 1
  · let t : O p := ⟨X i j,(mem_iff _).mpr b⟩
    exact ⟨t • H,(scale_map _ _ _).trans h.symm⟩
  have a : ‖(X i j)⁻¹‖ < 1 := by
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ (lt_of_not_ge b)
  let t : O p := ⟨(X i j)⁻¹,(mem_iff _).mpr a.le⟩
  have tn : t ≠ 0 := fun g => inv_ne_zero z (congrArg (inc p) g)
  have r : (inc p).mapMatrix H = inc p t • X := by
    change _ = (X i j)⁻¹ • X
    conv => rhs; arg 2; rw [h]
    rw [inv_smul_smul₀ z]
  exact (impossible two law clear d ⟨tn,(small _).mpr a,⟨i,j,w⟩,c,r⟩).elim

theorem bounded (e : ℂ_[p] ≃+* ℂ) {D : Mat 4 (k p)} (two : IsUnit (2 : k p))
    (law : Law D) (clear : Exclusion D) {y : Label → O p}
    (d : (red p).mapMatrix (data y) = D) : Bounded (embed e) (embed e ∘ y) := by
  intro Y h
  let X := e.symm.toRingHom.mapMatrix Y
  have j : e.toRingHom.mapMatrix X = Y := Matrix.ext fun _ _ => e.apply_symm_apply _
  have c : eqs ((inc p).mapMatrix (data y)) X = 0 := by
    apply Matrix.map_injective e.injective
    change e.toRingHom.mapMatrix _ = e.toRingHom.mapMatrix _
    rw [eqs_map,map_zero,j]
    change eqs ((embed e).mapMatrix (data y)) Y = 0
    rw [map_data]
    exact (complex_equations _ _).mp h
  obtain ⟨Z,z⟩ := integral two law clear d c
  have t : (embed e).mapMatrix Z = Y := (congrArg e.toRingHom.mapMatrix z).trans j
  exact fun i l => ⟨Z i l,congrArg (fun M : ComplexMat 4 => M i l) t⟩

def residueHom (p : ℕ) [Fact p.Prime] : ZMod p →+* k p :=
  letI := characteristic p
  ZMod.castHom (dvd_refl p) (k p)

theorem lift {n : ℕ} {z : Label → ZMod p} (odd : (8 : ZMod p) ≠ 0)
    (law : Law (data (residueHom p ∘ z)))
    (clear : Exclusion (data (residueHom p ∘ z)))
    (rank : RankAtMost (data z) n) {x : Params} (a : AlgebraicIndependent ℚ x) :
    finrank ℂ (joint x) ≤ n := by
  obtain ⟨e⟩ := complex_iso p
  obtain ⟨y,t,b⟩ := independent_lift e (residueHom p) z
  have two : IsUnit (2 : k p) := by
    rw [← map_ofNat (residueHom p) 2]
    exact (Compressed.Residue.two_unit odd).map _
  have d : (red p).mapMatrix (data y) = data (residueHom p ∘ z) := by
    rw [map_data,t]
  have h := prime_transfer e (residueHom p) odd t b (bounded e two law clear d) rank
  have l := degree_eight a
  have r := degree_eight b
  omega

open SymmetricCut.Compressed

abbrev marked := data (residueHom 1009 ∘ SymRank.sample)

theorem bound (law : Law marked) (clear : Exclusion marked)
    (base : finrank SymRank.k (SymRank.U Marked.chart) ≤ 3423)
    (rows : SymRank.Inputs Marked.chart) {x : Params} (a : AlgebraicIndependent ℚ x) :
    finrank ℂ (joint x) ≤ 3652 :=
  lift SymRank.eight law clear (SymRank.residue_bound base rows) a

theorem finish (law : Law marked) (clear : Exclusion marked)
    (base : finrank SymRank.k (SymRank.U Marked.chart) ≤ 3423)
    (rows : SymRank.Inputs Marked.chart) : GenericCount 4 31392 := by
  obtain ⟨x,a,_,_⟩ := independent_on_open (P:=fun _ : Params => True)
    ⟨1,one_ne_zero,fun _ _ => trivial⟩
  exact (exact_iff_joint a).mpr (bound law clear base rows a)

#print axioms bound
#print axioms finish
end SP03.SymmetricCut.Place.TracePole
end

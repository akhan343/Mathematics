module
public import SP03.SymAdaptBlock
public import SP03.SymSpectrumLaw
public import SP03.SymSpectrumUnproject
public import SP03.SymSpectrumPole

/-! The maximal-rank moment identities for an arbitrary matching pair
of spectral projectors at the mixed-characteristic place. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.Adapt
open Matrix PrimeFiber PrimeLift Series.Gauge.Plane.Pole.Compress TracePole TracePole.Spectrum
set_option maxHeartbeats 2000000
variable {m p : ℕ} [Fact p.Prime]

theorem moments (two : (2 : k p) ≠ 0) : Spectrum.HalfLaw m p := by
  intro U Z P Q t V j h dim
  have a := j.pole h
  let ρ := red p
  let D := ρ.mapMatrix U
  let Y := ρ.mapMatrix (P*Z)
  let B := ρ.mapMatrix P * D * ρ.mapMatrix Q
  have reg : ∀ x, ρ x ≠ 0 → IsUnit x :=
    fun x => (IsLocalRing.residue_ne_zero_iff_isUnit x).mp
  have gn : (J₀ m (O p) * spectral (P*U*Q) (P*Z)).map ρ =
      (J₀ m (O p)).map ρ * spectral B Y := by
    change ρ.mapMatrix _ = ρ.mapMatrix _ * _
    rw [map_mul,spectral_map,map_mul ρ.mapMatrix (P*U),map_mul ρ.mapMatrix P]
  have fm : (J₀ m (O p) * spectral (P*U*Q)ᵀ (P*Z)ᵀ).map ρ =
      (J₀ m (O p)).map ρ * spectral Bᵀ Yᵀ := by
    change ρ.mapMatrix _ = ρ.mapMatrix _ * _
    rw [map_mul,spectral_map,TracePole.map_tr,TracePole.map_tr,map_mul ρ.mapMatrix (P*U),map_mul ρ.mapMatrix P]
  have c : ∃ H, P*Z*(P*Z)ᵀ*(P*Z) = t • H ∧ H.map ρ = Y * Bᵀ * Y := by
    obtain ⟨H,e,r⟩ := a.cubic
    refine ⟨H,e,?_⟩
    have zq : Y * ρ.mapMatrix Q = Y := by
      unfold Y
      rw [← map_mul,a.zq]
    have pz : ρ.mapMatrix P * Y = Y := by
      unfold Y
      rw [← map_mul,a.pz]
    have l := j.map ρ
    change H.map ρ = Y * Dᵀ * Y at r
    rw [r,show B=ρ.mapMatrix P * D * ρ.mapMatrix Q from rfl,
      transpose_mul,transpose_mul,l.ps,l.qs,← Matrix.mul_assoc Y _ (_*_),
      zq,← Matrix.mul_assoc,Matrix.mul_assoc _ (ρ.mapMatrix P) Y,pz]
  have nj : (J₀ m (O p)).map ρ = J₀ m (k p) := map_j ρ
  have mixed := block two reg a.small a.ne a.ps a.qs a.pi a.qi a.pj a.qj
    jsq jtr a.pz a.zq a.col a.row dim.left dim.right (j.error_left h) (j.error_right h)
    gn fm (D:=B) (by rw [nj]; rfl)
      (by rw [nj,spectral,transpose_transpose,transpose_transpose]; rfl)
      a.ns a.ms c
  rw [nj] at mixed
  change Mixed D Y
  have yy : Y = ρ.mapMatrix P * ρ.mapMatrix Z := map_mul ρ.mapMatrix P Z
  change Mixed B Y at mixed
  rw [yy] at mixed ⊢
  exact ⟨(unproject_linear (j.map ρ) D).trans mixed.1,
    fun n => (unproject_mixed (j.map ρ) D n).trans (mixed.2 n)⟩

#print axioms moments
end SP03.SymmetricCut.Place.Adapt
end

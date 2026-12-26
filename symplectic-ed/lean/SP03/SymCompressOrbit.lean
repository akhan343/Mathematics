module
public import SP03.SymCompressCubic

/-! Apply the cubic and pencil criteria directly to the signed projector
on the 32-variable affine residue algebra. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Compressed.Residue
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open PrimeFiber PrimeLift Compress MvPolynomial Module Place Window _root_.SP03.SymmetricCut.Compressed.Pencil

set_option maxHeartbeats 2000000
variable {K I : Type} [Field K] {z : Label → K} (c : Chart (data z)) (two : IsUnit (2:K))

abbrev Alg (z : Label → K) := AlgebraAt (data z)

def sigma (z : Label → K) : Alg z →ₐ[K] Alg z :=
  Ideal.Quotient.liftₐ (PrimeFiber.ideal (data z)) ((cls (data z)).comp (Place.flip (firstSign K)))
    (fun _ k => Ideal.Quotient.eq_zero_iff_mem.mpr (flip_stable k))

def tau (z : Label → K) (two : IsUnit (2:K)) : Alg z →ₐ[K] Alg z :=
  Ideal.Quotient.liftₐ (PrimeFiber.ideal (data z)) ((cls (data z)).comp (Place.tr K))
    (fun _ k => Ideal.Quotient.eq_zero_iff_mem.mpr (tr_stable two k))

def mu (z : Label → K) : Alg z →ₐ[K] Alg z :=
  Ideal.Quotient.liftₐ (PrimeFiber.ideal (data z))
    ((cls (data z)).comp (Place.flip (Triple.parity K)))
    (fun _ k => Ideal.Quotient.eq_zero_iff_mem.mpr (mirror_stable k))

def P (z : Label → K) (two : IsUnit (2:K)) : Alg z →ₗ[K] Alg z :=
  (LinearMap.id - (mu z).toLinearMap).comp
    ((LinearMap.id - (tau z two).toLinearMap).comp (LinearMap.id - (sigma z).toLinearMap))

theorem P_cut (p : Place.polys K) :
    P z two (cls (data z) p) = cls (data z) (Place.cut K p) := by
  simp only [P,Place.cut,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,
    AlgHom.toLinearMap_apply,map_sub]
  rfl

theorem P_kill (y : Alg z) (h : sigma z y = y) : P z two y = 0 := by
  simp only [P,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,
    AlgHom.toLinearMap_apply,h,sub_self,map_zero]

def fixed (z : Label → K) (two : IsUnit (2:K)) (y : Alg z) :=
  sigma z y = y ∧ tau z two y = y ∧ mu z y = y

theorem P_fixed (y : Alg z) (h : fixed z two y) (a : Alg z) :
    P z two (y*a) = y * P z two a := by
  simp only [P,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,
    AlgHom.toLinearMap_apply,map_sub,map_mul,h.1,h.2.1,h.2.2,mul_sub]

theorem surjective (h : IsUnit (2:K)) : Function.Surjective (read c) := by
  intro y
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (PrimeFiber.ideal (data z)) y
  exact ⟨c.shrink p,read_shrink c h p⟩

def sector (c : Chart (data z)) (two : IsUnit (2:K)) (d : ℕ) :=
  Pencil.piece (read c) (P z two) d

instance finite_sector (d : ℕ) : Module.Finite K (sector c two d) :=
  Module.Finite.iff_fg.mpr (((fg_words d).map _).map _)

theorem sector_image (d : ℕ) :
    (projected c d).map (read c).toLinearMap = sector c two d := by
  have e : (read c).toLinearMap.comp (project c) = (P z two).comp (read c).toLinearMap := by
    apply LinearMap.ext
    intro p
    exact (project_read c two p).trans (P_cut two (c.expand p)).symm
  rw [projected,← Submodule.map_comp,e,Submodule.map_comp]
  rfl

variable {g : I → Alg z} {b : Reduced 4 → Bool}

theorem generated (comm : ∀ i, fixed z two (g i))
    (sign : ∀ i, sigma z (letter (read c) i) =
      if b i then -letter (read c) i else letter (read c) i)
    (cub : cubics (read c) g b) :
    LinearMap.range (P z two) ≤ hull g (sector c two 2) :=
  cubic_generate (read c) (surjective c two) (P z two) (fun i => P_fixed two _ (comm i))
    (sigma z) (P_kill two) sign cub

theorem generated_five (comm : ∀ i, fixed z two (g i))
    (sign : ∀ i, sigma z (letter (read c) i) =
      if b i then -letter (read c) i else letter (read c) i)
    (cub : cubics (read c) g b) :
    LinearMap.range (P z two) ≤ hull g (sector c two 5) := by
  have l : sector c two 2 ≤ sector c two 5 :=
    piece_mono (read c) (P z two) (by decide : 2 ≤ 5)
  exact (generated c two comm sign cub).trans
    (hull_le (l.trans (base_le g _)) (hull_stable g _))

#print axioms sector_image
#print axioms generated
#print axioms generated_five

end SP03.SymmetricCut.Compressed.Residue
end

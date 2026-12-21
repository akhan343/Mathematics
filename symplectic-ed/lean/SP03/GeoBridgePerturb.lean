module
public import SP03.GeoBridgeNullity

/-! A real-linear perturbation of a symmetric complex Hessian in the cotangent directions of its kernel. The sign is independent of all complex coordinate choices. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags.Bridge
open Matrix Gauge
variable {m r : ℕ} {U Z W : ComplexMat m} {A B : Tall m r ℂ} {K : Sq r ℂ}

open Module

variable {D V : Type} [AddCommGroup D] [Module ℂ D] [AddCommGroup V] [Module ℂ V]
    {n k : ℕ} {L : D →ₗ[ℂ] Dual ℂ D}

abbrev SplitCoord (n k : ℕ) := Coord n × Coord k
abbrev BasisChange (D : Type) [AddCommGroup D] [Module ℂ D] (n k : ℕ) :=
  SplitCoord n k ≃ₗ[ℂ] D

variable (L : D →ₗ[ℂ] Dual ℂ D) (e : BasisChange D n k)
    (j : Dual ℂ D ≃ₗ[ℂ] SplitCoord n k) (b : Coord k ≃ₗ[ℂ] Dual ℂ (Coord k))

def Splits := ∀ x, L (e x)=0 ↔ x.1=0

def tangentProj := (LinearMap.snd ℂ (Coord n) (Coord k)).comp e.symm.toLinearMap

def filled : End ℂ (SplitCoord n k) :=
  j.toLinearMap.comp ((L.comp e.toLinearMap) +
    (tangentProj e).dualMap.comp (b.toLinearMap.comp (LinearMap.snd ℂ (Coord n) (Coord k))))

theorem filled_apply (x : SplitCoord n k) :
    filled L e j b x = j (L (e x) + (tangentProj e).dualMap (b x.2)) := rfl

theorem filled_inj (l : ∀ x y, L x y=L y x) (s : Splits L e) :
    Function.Injective (filled L e j b) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x w
  rw [filled_apply,map_eq_zero_iff _ j.injective] at w
  have u : b x.2=0 := by
    apply LinearMap.ext
    intro y
    have t := DFunLike.congr_fun w (e (0,y))
    rw [LinearMap.add_apply,l,(s _).mpr rfl,LinearMap.zero_apply,zero_add,LinearMap.dualMap_apply,
      tangentProj,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply] at t
    exact t
  rw [u,map_zero,add_zero] at w
  exact Prod.ext ((s x).mp w) ((map_eq_zero_iff _ b.injective).mp u)

def perturb (g : V ≃ₗ[ℂ] Coord k) (f : End ℂ V) : End ℝ (SplitCoord n k) :=
  ((filled L e j b).restrictScalars ℝ).comp (block LinearMap.id g f)

theorem perturb_apply (s : Splits L e) (g : V ≃ₗ[ℂ] Coord k) (f : End ℂ V)
    (x : SplitCoord n k) :
    perturb L e j b g f x =
      j (L (e x) + (tangentProj e).dualMap (b (hermitian g f x.2))) := by
  have a (v : Coord k) : L (e (x.1,v))=L (e (x.1,0)) := by
    have t := (s (0,v)).mpr rfl
    rw [show (x.1,v)=(x.1,(0:Coord k))+(0,v) by simp,map_add,map_add,t,add_zero]
  change filled L e j b (x.1,hermitian g f x.2) = _
  rw [filled_apply,a,← a x.2]

theorem perturb_det (g : V ≃ₗ[ℂ] Coord k) (f : End ℂ V) :
    LinearMap.det (perturb L e j b g f) = (-1:ℝ)^k *
      (Complex.normSq (LinearMap.det (filled L e j b)) * Complex.normSq (LinearMap.det f)) := by
  rw [perturb,LinearMap.det_comp,block_det,LinearMap.det_restrictScalars,
    Algebra.norm_complex_eq,LinearMap.det_id,Complex.normSq_one,one_mul,mul_left_comm]
  rfl

theorem perturb_sign [FiniteDimensional ℂ V] (l : ∀ x y, L x y=L y x) (s : Splits L e)
    (g : V ≃ₗ[ℂ] Coord k) (f : End ℂ V) (i : Function.Injective f) :
    LinearMap.det (perturb L e j b g f) ≠ 0 ∧
    orientation (LinearMap.det (perturb L e j b g f))=(-1:ℂ)^k := by
  have p := mul_pos (positive _ (filled_inj L e j b l s)) (positive f i)
  rw [perturb_det]
  exact ⟨mul_ne_zero (by simp) p.ne',orientation_eq p k⟩

theorem exists_splitting [FiniteDimensional ℂ D] (w : finrank ℂ (LinearMap.ker L)=k) :
    ∃ n, ∃ e : BasisChange D n k, Splits L e := by
  obtain ⟨N,h⟩ := (LinearMap.ker L).exists_isCompl
  let i := (coordinates N).symm
  let g := LinearEquiv.ofFinrankEq (Coord k) (LinearMap.ker L)
    (by rw [w,finrank_pi,Fintype.card_fin])
  let e := (i.prodCongr g).trans (N.prodEquivOfIsCompl _ h.symm)
  refine ⟨_,e,?_⟩
  intro x
  change L ((i x.1).val+(g x.2).val)=0 ↔ x.1=0
  rw [map_add,LinearMap.mem_ker.mp (g x.2).property,add_zero]
  constructor
  · intro t
    have w : (i x.1).val=0 := (Submodule.disjoint_def.mp h.disjoint) _
      (LinearMap.mem_ker.mpr t) (i x.1).property
    exact (map_eq_zero_iff _ i.injective).mp (Subtype.ext w)
  intro t
  rw [t,map_zero,Submodule.coe_zero,map_zero]

def targetChart [FiniteDimensional ℂ D] : Dual ℂ D ≃ₗ[ℂ] SplitCoord n k :=
  LinearEquiv.ofFinrankEq _ _ (by rw [Subspace.dual_finrank_eq,e.finrank_eq])

def dualChart (k : ℕ) : Coord k ≃ₗ[ℂ] Dual ℂ (Coord k) :=
  LinearEquiv.ofFinrankEq _ _ Subspace.dual_finrank_eq.symm

variable {a : ℕ} {P Q : Plane a} {C R : Rect m a ℂ} {d : Fin a → ℂ}

theorem same_dimension (u : AlgebraicIndependent ℚ (flat U)) (p : Critical U A B K)
    (z : matrix A B K≠0) (b : r≤m) (v : Adapted U (matrix A B K) C R d)
    (y : TransverseZero U (matrix A B K) C R (r-(matrix A B K).rank) P Q)
    (w : a=m-(matrix A B K).rank) :
    finrank ℂ (LinearMap.ker (quotientHess u p z)) =
      finrank ℂ (directionsAt U (matrix A B K) C R P Q) := by
  have g := transverse_rank v y
  rw [nullity u p z b]
  have j : (matrix A B K).rank ≤ r := by
    rw [factor_rank p]
    simpa using (rank_le_card_width K)
  generalize (matrix A B K).rank=l at *
  generalize finrank ℂ (directionsAt U (matrix A B K) C R P Q)=o at *
  generalize he : r-l=h at *
  have c : 2*a-h = 2*(m-r)+h := by omega
  have t : h*(h-1)+h=h*h := by cases h <;> simp [Nat.mul_add]
  rw [c] at g
  nlinarith

theorem perturbed_hessian (u : AlgebraicIndependent ℚ (flat U)) (p : Critical U A B K)
    (z : matrix A B K≠0) (b : r≤m) (v : Adapted U (matrix A B K) C R d)
    (y : TransverseZero U (matrix A B K) C R (r-(matrix A B K).rank) P Q)
    (w : a=m-(matrix A B K).rank) :
    let t := finrank ℂ (directionsAt U (matrix A B K) C R P Q)
    ∃ n, ∃ e : BasisChange (Tangent A B K) n t, Splits (quotientHess u p z) e ∧
      ∀ J : Dual ℂ (Tangent A B K) ≃ₗ[ℂ] SplitCoord n t,
        ∀ B' : Coord t ≃ₗ[ℂ] Dual ℂ (Coord t),
        let F := perturb (quotientHess u p z) e J B' (coordinates _) (derivative v y)
        LinearMap.det F ≠ 0 ∧ orientation (LinearMap.det F)=residue v y := by
  obtain ⟨n,e,s⟩ := exists_splitting _ (same_dimension u p z b v y w)
  refine ⟨n,e,s,fun J B' => ?_⟩
  have q := perturb_sign _ e J B' (quotient_symm u p z) s (coordinates _) _ (derivative_inj v y)
  exact ⟨q.1,q.2.trans (by rw [residue_eq]; exact_mod_cast transverse_sign v y)⟩

end SP03.Series.Flags.Bridge
end

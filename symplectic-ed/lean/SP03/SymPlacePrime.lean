module
public import SP03.SymPlaceLift

/-! Independent p-adic lifts of a specified prime-field datum. Using an abstract
field identification does not transfer any archimedean or Hahn boundedness. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place
open Matrix MvPolynomial PrimeFiber PrimeLift Module Series.Gauge.Plane.Pole
open Filter Topology
set_option maxHeartbeats 1500000

variable {p n : ℕ} [Fact p.Prime]

theorem affine_independent {x : Params} (a : AlgebraicIndependent ℚ x)
    (b d : Label → ℚ) (nz : ∀ i, d i ≠ 0) :
    AlgebraicIndependent ℚ (fun i => (b i : ℂ) + (d i : ℂ) * x i) := by
  let T := aeval (R:=ℚ) (fun i => C (b i) + C (d i) * X i : Label → MvPolynomial Label ℚ)
  let S := aeval (R:=ℚ) (fun i => C (d i)⁻¹ * (X i - C (b i)) : Label → MvPolynomial Label ℚ)
  have t : S.comp T = AlgHom.id ℚ _ := by
    ext i : 1
    simp only [AlgHom.comp_apply,T,S,aeval_X,map_add,map_mul,aeval_C,algebraMap_eq,
      AlgHom.id_apply]
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ (nz i),map_one,one_mul,add_sub_cancel]
  have h : (aeval (R:=ℚ) x).comp T = aeval (fun i => (b i : ℂ) + (d i : ℂ) * x i) := by
    ext i : 1
    simp [T]
  rw [algebraicIndependent_iff_injective_aeval,← h]
  intro q r v
  have eq : T q = T r := a v
  have u := congrArg S eq
  change (S.comp T) q = (S.comp T) r at u
  rwa [t] at u

theorem shrink (v : ℂ_[p]) : ∃ n : ℕ, ‖(p:ℂ_[p])^n * v‖ < 1 := by
  have h : ‖(p:ℂ_[p])‖ < 1 := by
    have t := (small (p:O p)).mp (by rw [map_natCast,red_p])
    rwa [map_natCast] at t
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h).mul_const ‖v‖
  rw [zero_mul] at t
  obtain ⟨n,w⟩ := (t.eventually (gt_mem_nhds zero_lt_one)).exists
  exact ⟨n,by rw [norm_mul,norm_pow]; exact w⟩

abbrev embed (e : ℂ_[p] ≃+* ℂ) := e.toRingHom.comp (inc p)

theorem independent_lift (e : ℂ_[p] ≃+* ℂ) (φ : ZMod p →+* k p)
    (z : Label → ZMod p) :
    ∃ y : Label → O p, red p ∘ y = φ ∘ z ∧ AlgebraicIndependent ℚ (embed e ∘ y) := by
  obtain ⟨x,a,_,_⟩ := independent_on_open (P:=fun _ : Params => True)
    ⟨1,one_ne_zero,fun _ _ => trivial⟩
  choose d h using fun i => shrink (e.symm (x i))
  let u (i : Label) : O p :=
    ⟨(p:ℂ_[p])^(d i) * e.symm (x i),(mem_iff _).mpr (h i).le⟩
  let y (i : Label) : O p := (z i).val + u i
  refine ⟨y,?_,?_⟩
  · funext i
    change red p ((z i).val + u i) = φ (z i)
    rw [map_add,(small _).mpr (show ‖inc p (u i)‖ < 1 from h i),add_zero,map_natCast,
      ← map_natCast φ,ZMod.natCast_zmod_val]
  have t : embed e ∘ y =
      fun i => (((z i).val:ℚ):ℂ) + (((p:ℚ)^d i : ℚ):ℂ) * x i := by
    funext i
    change embed e ((z i).val + u i) = _
    rw [map_add,map_natCast]
    change _ + e ((p:ℂ_[p])^(d i) * e.symm (x i)) = _
    rw [map_mul,map_pow,map_natCast,RingEquiv.apply_symm_apply,Rat.cast_natCast,Rat.cast_pow,
      Rat.cast_natCast]
  rw [t]
  exact affine_independent a (fun i => (z i).val) (fun i => (p:ℚ)^d i)
    (fun _ => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))

theorem prime_transfer (e : ℂ_[p] ≃+* ℂ) (φ : ZMod p →+* k p) (odd : (8 : ZMod p) ≠ 0)
    {z : Label → ZMod p} {y : Label → O p} (t : red p ∘ y = φ ∘ z)
    (a : AlgebraicIndependent ℚ (embed e ∘ y)) (h : Bounded (embed e) (embed e ∘ y))
    (c : RankAtMost (data z) n) : finrank ℂ (joint (embed e ∘ y)) ≤ n := by
  have r : RingHom.ker (red p) ≤ Ring.jacobson (O p) := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, red, IsLocalRing.ker_residue]
  have u : IsUnit (8 : O p) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit,map_ofNat,← map_ofNat φ 8]
    exact (map_ne_zero_iff φ φ.injective).mpr odd
  apply specialize _ (red p) IsLocalRing.residue_surjective r u a h
  rw [t,← map_data]
  exact extend φ c

end SP03.SymmetricCut.Place
end

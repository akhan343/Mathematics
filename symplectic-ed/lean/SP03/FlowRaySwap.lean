module
public import SP03.FlowRayOrbit

/-! The two roots of the moving quadratic can be exchanged by an
automorphism fixing the chosen velocity coordinate and the base field. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.FlowPole
open Cardinal
set_option maxHeartbeats 2000000

theorem fresh_scalar (K : IntermediateField ℚ ℂ) [Countable K] :
    ∃ u : ℂ, Transcendental K u := by
  obtain ⟨s,h⟩ := exists_isTranscendenceBasis K ℂ
  have p : ℵ₀ < #ℂ := by rw [mk_complex]; exact aleph0_lt_continuum
  have q : #ℂ = #s :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ h mk_le_aleph0 p
  obtain ⟨i⟩ := mk_ne_zero_iff.mp (show #s ≠ 0 by rw [← q]; exact mk_ne_zero_iff.mpr inferInstance)
  exact ⟨i.val,h.1.transcendental i⟩

theorem moving_swap (K : IntermediateField ℚ ℂ) [Countable K] {a b r c x : ℂ}
    (ha : a ∈ K) (hb : b ∈ K) (hr : r ∈ K) (hc : c ∈ K) (hx : x ∈ K)
    (na : a ≠ 0) (nr : r ≠ 0) (nc : c ≠ 0) :
    ∃ z u v : ℂ, Transcendental K z ∧ u ≠ v ∧
      u^2*a+2*u*(b+(z-x)*c)+r=0 ∧ v^2*a+2*v*(b+(z-x)*c)+r=0 ∧
      ∃ f : ℂ ≃ₐ[K] ℂ, f z=z ∧ f u=v := by
  obtain ⟨u,tu⟩ := fresh_scalar K
  let v := r/a/u
  let z := x+(-a*(u+v)/2-b)/c
  have alg {y : ℂ} (hy : y ∈ K) : IsAlgebraic K y :=
    isAlgebraic_algebraMap (A:=ℂ) (⟨y,hy⟩ : K)
  have nu := tu.ne_zero
  have nv : v ≠ 0 := div_ne_zero (div_ne_zero nr na) nu
  have uv : u*v = r/a := by rw [mul_comm]; exact div_mul_cancel₀ _ nu
  have rev : r/a/v = u := (div_eq_iff nv).mpr uv.symm
  have tv : Transcendental K v := by
    intro h
    apply tu
    rw [← rev,div_eq_mul_inv (r/a) v]
    exact (alg (K.div_mem hr ha)).mul h.inv
  have ne : u ≠ v := by
    intro h
    apply tu
    apply IsAlgebraic.of_pow (by decide : 0 < 2)
    rw [← h] at uv
    rw [sq,uv]
    exact alg (K.div_mem hr ha)
  have mid : b+(z-x)*c = -a*(u+v)/2 := by
    rw [show z=x+(-a*(u+v)/2-b)/c from rfl,add_sub_cancel_left,div_mul_cancel₀ _ nc,
      add_sub_cancel]
  have yr : u*v*a = r := by rw [uv,div_mul_cancel₀ _ na]
  have pu : u^2*a+2*u*(b+(z-x)*c)+r=0 := by
    rw [mid]
    linear_combination -yr
  have pv : v^2*a+2*v*(b+(z-x)*c)+r=0 := by
    rw [mid]
    linear_combination -yr
  have tz : Transcendental K z := by
    intro h
    have hm := (alg hb).add ((h.sub (alg hx)).mul (alg hc))
    have ht : IsAlgebraic K (a*u+(b+(z-x)*c)) := by
      apply IsAlgebraic.of_pow (by decide : 0 < 2)
      rw [show (a*u+(b+(z-x)*c))^2 = (b+(z-x)*c)^2-a*r by linear_combination a*pu]
      exact (hm.pow 2).sub ((alg ha).mul (alg hr))
    apply tu
    have s := (alg ha).inv.mul (ht.sub hm)
    rwa [add_sub_cancel_right,inv_mul_cancel_left₀ na] at s
  refine ⟨z,u,v,tz,ne,pu,pv,?_⟩
  have au : AlgebraicIndependent K (fun _ : Unit => u) :=
    algebraicIndependent_unique_type_iff.mpr tu
  have av : AlgebraicIndependent K (fun _ : Unit => v) :=
    algebraicIndependent_unique_type_iff.mpr tv
  obtain ⟨f,h⟩ := conjugate_over au av
  have fu : f u=v := h ()
  have fix {y : ℂ} (e : y ∈ K) : f y=y := f.commutes (⟨y,e⟩ : K)
  have fv : f v=u := by
    change f (r/a/u) = u
    rw [map_div₀,map_div₀,fix hr,fix ha,fu,rev]
  refine ⟨f,?_,fu⟩
  unfold z
  rw [map_add,fix hx,map_div₀,fix hc,map_sub,fix hb,map_div₀,map_mul,map_neg,fix ha,
    map_add,fu,fv,add_comm v u,map_ofNat]

#print axioms moving_swap
end SP03.Series.DiagPhase.FlowPole


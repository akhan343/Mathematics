module

public import FR11.CompletionAlgebra

/-!
# Existence of an injective normal pair along the hemisphere contraction

At each time the transport determinant is nonzero on the diagonal over the
compact shell. A tube around that slice works in both directions. Consequently
the existence of a smooth injective pair is locally constant in time.
-/
@[expose] public section
noncomputable section
open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
namespace FR11.Cart.Transport

theorem shell_compact : IsCompact shell := by
  apply (isCompact_closedBall (0 : Z) 1).of_isClosed_subset
  · change IsClosed ({z : Z | (z 2).im = 0} ∩ ({z : Z | 0 ≤ (z 2).re} ∩
      ({z : Z | (1/2 : ℝ) ≤ ∑ i, ‖z i‖^2} ∩ {z : Z | ∑ i, ‖z i‖^2 ≤ (1:ℝ)})))
    apply IsClosed.inter (isClosed_eq (by fun_prop) continuous_const)
    apply IsClosed.inter (isClosed_le continuous_const (by fun_prop))
    exact (isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_le (by fun_prop) continuous_const)
  · intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    have h : ‖z i‖^2 ≤ ∑ j, ‖z j‖^2 :=
      Finset.single_le_sum (f := fun j => ‖z j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [hz.2.2.2]

theorem shell_ne {z : Z} (hz : z ∈ shell) : z ≠ 0 := by
  intro h
  have e := hz.2.2.1
  rw [h] at e
  norm_num at e

def pole : Z := Pi.single 2 1

def route (t : unitInterval) (z : Z) : Z :=
  (t : ℝ) • z + (1 - (t : ℝ)) • pole

@[simp] theorem route_zero (z : Z) : route 0 z = pole := by
  change (0 : ℝ) • z + (1 - (0 : ℝ)) • pole = pole
  simp

@[simp] theorem route_one (z : Z) : route 1 z = z := by
  change (1 : ℝ) • z + (1 - (1 : ℝ)) • pole = z
  simp

theorem route_ne (t : unitInterval) {z : Z} (hz : z ∈ shell) : route t z ≠ 0 := by
  rcases lt_or_eq_of_le t.property.2 with ht | ht
  · intro h
    have e := congrArg Complex.re (congrFun h 2)
    simp [route, pole, Complex.real_smul] at e
    nlinarith [mul_nonneg t.property.1 hz.2.1]
  · have e : t = 1 := Subtype.ext ht
    rw [e, route_one]
    exact shell_ne hz

theorem route_smooth (t : unitInterval) : ContDiff ℝ ∞ (route t) := by
  unfold route
  fun_prop

theorem route_cont : Continuous (fun u : unitInterval × Z => route u.1 u.2) := by
  unfold route
  fun_prop

def good (F : Z → Start) (t : unitInterval) : Prop :=
  ∃ N : Z → Pair, ContDiff ℝ ∞ N ∧
    ∀ z ∈ shell, (F (route t z))ᵀ * N z = 0 ∧ Function.Injective (N z).mulVec

def transportDet (F : Z → Start) (s t : unitInterval) (z : Z) : ℝ :=
  (step (F (route s z)) (F (route t z))).det

theorem propagate {F : Z → Start} (hs : ContDiff ℝ ∞ F) (s t : unitInterval)
    (he : ∀ z ∈ shell, transportDet F s t z ≠ 0) (h : good F s) : good F t := by
  obtain ⟨N, hn, ne⟩ := h
  refine ⟨fun z => step (F (route s z)) (F (route t z)) * N z, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    exact smoothMul (smoothStep (hs.comp (route_smooth s)).contDiffAt
      (hs.comp (route_smooth t)).contDiffAt) hn.contDiffAt
  · intro z hz
    exact ⟨step_normal _ _ _ (ne z hz).1, step_injective _ _ _ (ne z hz).2 (he z hz)⟩

theorem transport_cont {F : Z → Start} (hs : ContDiff ℝ ∞ F) (t : unitInterval) :
    Continuous (fun u : unitInterval × Z =>
      transportDet F t u.1 u.2 * transportDet F u.1 t u.2) := by
  have hf : Continuous (fun u : unitInterval × Z => F (route t u.2)) :=
    (hs.comp (route_smooth t)).continuous.comp continuous_snd
  have hg := hs.continuous.comp route_cont
  exact (step_continuous.comp (hf.prodMk hg)).matrix_det.mul
    (step_continuous.comp (hg.prodMk hf)).matrix_det

private theorem tube_constant (D : unitInterval → unitInterval → Z → ℝ)
    (A : unitInterval → Prop)
    (hc : ∀ t, Continuous (fun u : unitInterval × Z => D t u.1 u.2 * D u.1 t u.2))
    (hd : ∀ t, ∀ z ∈ shell, D t t z ≠ 0)
    (hp : ∀ s t, (∀ z ∈ shell, D s t z ≠ 0) → A s → A t) :
    IsLocallyConstant A := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro b
  apply isOpen_iff_forall_mem_open.mpr
  intro t ht
  let U : Set (unitInterval × Z) := {u | D t u.1 u.2 * D u.1 t u.2 ≠ 0}
  have hu : IsOpen U := isOpen_ne_fun (hc t) (continuous_const (y := (0 : ℝ)))
  have hdiag : ({t} : Set unitInterval) ×ˢ shell ⊆ U := by
    rintro ⟨s,z⟩ ⟨h,hz⟩
    have e : s = t := h
    subst s
    exact mul_ne_zero (hd t z hz) (hd t z hz)
  obtain ⟨u,v,ho,_,htu,hsv,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton shell_compact hu hdiag
  refine ⟨u,?_,ho,htu rfl⟩
  intro s hu'
  have he (z : Z) (hz : z ∈ shell) : D t s z ≠ 0 ∧ D s t z ≠ 0 :=
    mul_ne_zero_iff.mp (hsub (show (s,z) ∈ u ×ˢ v from ⟨hu',hsv hz⟩))
  change A s = b
  have hb : A t = b := ht
  rw [← hb]
  exact propext ⟨hp s t (fun z hz => (he z hz).2),
    hp t s (fun z hz => (he z hz).1)⟩

theorem locally_good {F : Z → Start} (hs : ContDiff ℝ ∞ F)
    (hi : ∀ z, z ≠ 0 → Function.Injective (F z).mulVec) : IsLocallyConstant (good F) :=
  tube_constant (transportDet F) (good F) (transport_cont hs)
    (fun t z hz => step_self_det _ (hi (route t z) (route_ne t hz))) (propagate hs)

theorem raw_completion (F : Z → Start) (hs : ContDiff ℝ ∞ F)
    (hi : ∀ z, z ≠ 0 → Function.Injective (F z).mulVec) :
    ∃ N : Z → Pair, ContDiff ℝ ∞ N ∧
      ∀ z ∈ shell, (F z)ᵀ * N z = 0 ∧ Function.Injective (N z).mulVec := by
  have hp : pole ≠ 0 := by
    intro h
    have := congrFun h 2
    simp [pole] at this
  obtain ⟨N, ho, hu⟩ := exists_initial (F pole) (hi _ hp)
  have h₀ : good F 0 := ⟨fun _ => N, contDiff_const, fun z _ => by rw [route_zero]; exact ⟨ho,hu⟩⟩
  have h₁ : good F 1 := ((locally_good hs hi).apply_eq_of_preconnectedSpace 0 1) ▸ h₀
  simpa only [good, route_one] using h₁

end FR11.Cart.Transport

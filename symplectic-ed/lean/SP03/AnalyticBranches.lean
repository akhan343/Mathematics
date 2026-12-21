module
public import SP03.LinearIntegral
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Topology.Algebra.MvPolynomial

/-! Analytic branches and completeness for a moving linear datum.
The second assertion uses a locally constant *full* fiber count. -/
@[expose] public section
noncomputable section
namespace SP03
open Filter Topology
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ E] [FiniteDimensional ℂ V]

def Branch (F : E → V → V) (a : E) (x : V) (g : E → V) : Prop :=
  g a = x ∧ AnalyticAt ℂ g a ∧ (∀ᶠ u in 𝓝 a, F u (g u) = 0) ∧
    ∀ᶠ p : E × V in 𝓝 (a,x), F p.1 p.2 = 0 → p.2 = g p.1

theorem branch_at {F : E → V → V} {a : E} {x : V}
    (smooth : ContDiff ℂ ⊤ fun p : E × V => F p.1 p.2)
    (zero : F a x = 0) (reg : RegularAt (F a) x) : ∃ g, Branch F a x g := by
  let G := fun p : E × V => (p.1,F p.1 p.2)
  have sm : ContDiffAt ℂ ⊤ G (a,x) := (contDiff_fst.prodMk smooth).contDiffAt
  let L := fderiv ℂ G (a,x)
  have dd : HasStrictFDerivAt G L (a,x) := sm.analyticAt.hasStrictFDerivAt
  have sur := lift_surj (F:=F) dd.hasFDerivAt reg
  have inj := LinearMap.ker_eq_bot.mpr (LinearMap.injective_iff_surjective.mpr
    (LinearMap.range_eq_top.mp sur))
  let e : (E × V) ≃L[ℂ] (E × V) := ContinuousLinearEquiv.ofBijective L inj sur
  have de : HasStrictFDerivAt G (e : (E × V) →L[ℂ] (E × V)) (a,x) := dd
  let b := de.localInverse G e (a,x)
  have eq : G (a,x) = (a,0) := Prod.ext rfl zero
  have inv : ContDiffAt ℂ ⊤ b (a,0) := by
    rw [← eq]
    exact sm.to_localInverse de.hasFDerivAt (by simp)
  let g := fun u => (b (u,0)).2
  have d : ContDiffAt ℂ ⊤ (fun u : E => (u,(0:V))) a := by fun_prop
  have r : b (a,0) = (a,x) := by rw [← eq]; exact de.localInverse_apply_image
  refine ⟨g,congrArg Prod.snd r,((inv.comp a d).snd).analyticAt,?_,?_⟩
  · have t : Tendsto (fun u : E => (u,(0:V))) (𝓝 a) (𝓝 (G (a,x))) := by
      rw [eq]; exact d.continuousAt
    filter_upwards [t.eventually de.eventually_right_inverse] with u h
    obtain ⟨l,k⟩ := Prod.mk.inj (show ((b (u,0)).1,F (b (u,0)).1 (g u)) = (u,0) from h)
    rwa [l] at k
  · filter_upwards [de.eventually_left_inverse] with p h z
    have t : G p = (p.1,0) := Prod.ext rfl z
    rw [t] at h
    exact congrArg Prod.snd h.symm

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
theorem branches_separated {n : ℕ} {F : E → V → V} {a : E} {x : Fin n → V} {g : Fin n → E → V}
    (h : ∀ i, Branch F a (x i) (g i)) (inj : Function.Injective x) :
    ∀ᶠ u in 𝓝 a, Function.Injective fun i => g i u := by
  have t : ∀ᶠ u in 𝓝 a, ∀ i j, i ≠ j → g i u ≠ g j u := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun _ k => (k e).elim
    have nz : g i a ≠ g j a := by rw [(h i).1,(h j).1]; exact inj.ne e
    have p : ∀ᶠ u in 𝓝 a, g i u ≠ g j u :=
      (((h i).2.1.continuousAt.sub (h j).2.1.continuousAt).eventually_ne (sub_ne_zero.mpr nz)).mono
        fun _ t => sub_ne_zero.mp t
    exact p.mono fun _ k _ => k
  exact t.mono fun _ p _ _ e => by_contra fun k => p _ _ k e

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
theorem branches_exhaust {n : ℕ} {F : E → V → V} {a : E} {x : Fin n → V} {g : Fin n → E → V}
    (h : ∀ i, Branch F a (x i) (g i)) (inj : Function.Injective x)
    (count : ∀ᶠ u in 𝓝 a, Nonempty ({z // F u z = 0} ≃ Fin n)) :
    ∀ᶠ u in 𝓝 a, ∀ z, F u z = 0 → ∃ i, z = g i u := by
  have eq := eventually_all.mpr fun i => (h i).2.2.1
  filter_upwards [count,branches_separated h inj,eq] with u hu hi he z hz
  obtain ⟨e⟩ := hu
  let f : Fin n → {z // F u z = 0} := fun i => ⟨g i u,he i⟩
  have fi : Function.Injective f := fun _ _ q => hi (congrArg Subtype.val q)
  obtain ⟨i,eq⟩ := Finite.surjective_of_injective (e.injective.comp fi) (e ⟨z,hz⟩)
  exact ⟨i,congrArg Subtype.val (e.injective eq).symm⟩

end SP03
end

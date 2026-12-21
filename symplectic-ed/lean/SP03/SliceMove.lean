module
public import SP03.SliceRigid

/-! Simultaneous perturbation away from a nonzero polynomial, even when
every point of the original list lies on its vanishing locus. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Slice
open Matrix

open Filter Metric Topology MvPolynomial TrivSqZeroExt
variable {ι : Type} [Fintype ι] {P : ι → Pol ι} {x : ι → ℂ}

def Rigid (P : ι → Pol ι) (x : ι → ℂ) : Prop :=
  ∀ z, (∀ i, eval₂Hom liftC (jet x z) (P i)=liftC (polys P x i)) → z=0

theorem jet_deriv (x z : ι → ℂ) (f : Pol ι) :
    HasDerivAt (fun t : ℂ => eval (x+t • z) f)
      (eval₂Hom liftC (jet x z) f).snd 0 := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C,eval₂Hom_C]
    exact hasDerivAt_const _ _
  | add p q hp hq => simp only [map_add,snd_add]; exact hp.add hq
  | mul_X p i hp =>
    have hi := hasDerivAt_pi.mp (line_deriv x z) i
    simp only [map_mul,eval_X,eval₂Hom_X',DualNumber.snd_mul,base_eval]
    simpa only [zero_smul,add_zero,add_comm,mul_comm,jet] using! hp.mul hi

theorem jet_slope (P : ι → Pol ι) (x z : ι → ℂ) (i : ι) :
    (eval₂Hom liftC (jet x z) (P i)).snd = fderiv ℂ (polys P) x z i := by
  have t := (smooth P).hasStrictFDerivAt (x := x + (0:ℂ) • z) (by simp)
  have e := hasDerivAt_pi.mp (t.hasFDerivAt.comp_hasDerivAt (0:ℂ) (line_deriv x z)) i
  simpa only [zero_smul,add_zero] using (jet_deriv x z (P i)).unique e

theorem criterion : Rigid P x ↔ IsUnit (fderiv ℂ (polys P) x) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  constructor
  · intro h
    have b : Function.Injective (fderiv ℂ (polys P) x) := by
      intro z w eq
      apply sub_eq_zero.mp
      apply h
      intro i
      apply TrivSqZeroExt.ext (base_eval _ _ _)
      rw [jet_slope,map_sub,eq,sub_self]
      rfl
    exact ⟨b,LinearMap.surjective_of_injective (f:=(fderiv ℂ (polys P) x).toLinearMap) b⟩
  · intro h z t
    apply h.1
    rw [map_zero]
    funext i
    rw [← jet_slope,t]
    rfl

theorem Rigid.regular (h : Rigid P x) : RegularAt (polys P) x := by
  intro y
  obtain ⟨z,rfl⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp (criterion.mp h)).2 y
  have t := (smooth P).hasStrictFDerivAt (x := x + (0:ℂ) • z) (by simp)
  refine ⟨z,?_⟩
  simpa only [zero_smul,add_zero,Function.comp_def] using!
    (t.hasFDerivAt.comp_hasDerivAt (0:ℂ) (line_deriv x z))

theorem rigid_open (P : ι → Pol ι) : IsOpen {x | Rigid P x} := by
  simp_rw [criterion]
  exact Units.isOpen.preimage ((smooth P).continuous_fderiv (by simp))

theorem Rigid.maps (h : Rigid P x) :
    Filter.map (polys P) (𝓝 x) = 𝓝 (polys P x) := by
  apply ((smooth P).hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
  exact LinearMap.range_eq_top.mpr
    (ContinuousLinearMap.isUnit_iff_bijective.mp (criterion.mp h)).2

theorem hit {s : Set (ι → ℂ)} (n : s ∈ 𝓝 x) {f : Pol ι} (b : f ≠ 0) :
    ∃ y ∈ s, eval y f ≠ 0 := by
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp n
  let t := fun i => ball (x i) r
  have large : ∀ i, (t i).Infinite := fun i =>
    infinite_of_mem_nhds (x i) (ball_mem_nhds _ hr)
  by_contra bad
  apply b
  apply MvPolynomial.funext_set t large
  intro y hy
  rw [map_zero]
  exact by_contra fun e => bad ⟨y,hh ((dist_pi_lt_iff hr).mpr fun i => hy i trivial),e⟩

theorem move {n : ℕ} (x : Fin n → ι → ℂ) (inj : Function.Injective x)
    (eq : ∀ i, polys P (x i) = 0) (reg : ∀ i, Rigid P (x i))
    {f : Pol ι} (b : f ≠ 0) :
    ∃ (y : ι → ℂ) (z : Fin n → ι → ℂ), Function.Injective z ∧
      ∀ i, polys P (z i)=y ∧ Rigid P (z i) ∧ eval (z i) f ≠ 0 := by
  let U (i : Fin n) := {y | ∀ j, i ≠ j → dist y (x i) < dist y (x j)}
  have nb (i : Fin n) : U i ∈ 𝓝 (x i) := by
    change ∀ᶠ y in 𝓝 (x i), ∀ j, i ≠ j → dist y (x i) < dist y (x j)
    apply eventually_all.mpr
    intro j
    by_cases h : i = j
    · exact Eventually.of_forall fun _ ne => (ne h).elim
    have l : dist (x i) (x i) < dist (x i) (x j) := by
      rw [dist_self]; exact dist_pos.mpr (inj.ne h)
    have e : ∀ᶠ y in 𝓝 (x i), dist y (x i) < dist y (x j) :=
      (isOpen_lt (continuous_id.dist continuous_const)
        (continuous_id.dist continuous_const)).mem_nhds l
    exact e.mono fun _ ht _ => ht
  let ok (i : Fin n) (w : ι → ℂ) := w ∈ U i ∧ Rigid P w
  have all : ∀ᶠ y in 𝓝 (0 : ι → ℂ), ∀ i, ∃ w, ok i w ∧ polys P w=y := by
    apply eventually_all.mpr
    intro i
    have g := image_mem_map (m:=polys P) (inter_mem (nb i) ((rigid_open P).mem_nhds (reg i)))
    rw [(reg i).maps,eq] at g
    exact g
  have opn (i : Fin n) : IsOpen {w | ok i w} := by
    have k : IsOpen (U i) := by
      unfold U
      simp_rw [Set.ofPred_forall]
      apply isOpen_iInter_of_finite
      intro j
      apply isOpen_iInter_of_finite
      intro _
      exact isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
    exact k.inter (rigid_open P)
  have o (i : Fin n) : IsOpen {w | ok i w ∧ eval w f ≠ 0} :=
    (opn i).inter (isOpen_ne_fun (continuous_eval f) continuous_const)
  let good (i : Fin n) := {w | ok i w ∧ eval w f ≠ 0}
  have aux (s : Finset (Fin n)) : ∃ y : ι → ℂ,
      (∀ i, ∃ w, ok i w ∧ polys P w=y) ∧ ∀ i ∈ s, y ∈ polys P '' good i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,all.self_of_nhds,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨y,l,h⟩ := ih
      have t : ∀ᶠ v in 𝓝 y, ∀ j, ∃ w, ok j w ∧ polys P w=v := by
        apply eventually_all.mpr
        intro j
        obtain ⟨w,k,rfl⟩ := l j
        have e := image_mem_map (m:=polys P) ((opn j).mem_nhds k)
        rw [k.2.maps] at e
        exact e
      have q : ∀ᶠ v in 𝓝 y, ∀ j ∈ s, v ∈ polys P '' good j := by
        apply eventually_all.mpr
        intro j
        by_cases hj : j ∈ s
        · obtain ⟨w,k,rfl⟩ := h j hj
          have e := image_mem_map (m:=polys P) ((o j).mem_nhds k)
          rw [k.1.2.maps] at e
          exact (eventually_mem_set.mpr e).mono fun _ u _ => u
        · exact Eventually.of_forall fun _ h' => (hj h').elim
      obtain ⟨w,k,rfl⟩ := l i
      have e := ((smooth P).continuous.tendsto w).eventually (t.and q)
      obtain ⟨v,⟨p,a⟩,j⟩ := hit (inter_mem ((opn i).mem_nhds k) e) b
      refine ⟨polys P v,a.1,?_⟩
      intro l m
      rcases Finset.mem_insert.mp m with rfl|u
      · exact ⟨v,⟨p,j⟩,rfl⟩
      · exact a.2 _ u
  obtain ⟨y,_,g⟩ := aux Finset.univ
  choose z hz he using fun i => g i (Finset.mem_univ _)
  refine ⟨y,z,?_,fun i => ⟨he i,(hz i).1.2,(hz i).2⟩⟩
  intro i j e
  by_contra h
  have a := (hz i).1.1 j h
  rw [e] at a
  exact lt_asymm a ((hz j).1.1 i (Ne.symm h))

end SP03.Series.Gauge.Slice
end

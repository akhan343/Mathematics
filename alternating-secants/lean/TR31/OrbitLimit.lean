module
public import TR31.Orbit
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix

/-!
# Independent translates persist under coordinate degenerations

An element of the limiting subspace must have a vector representative
continuous at zero, belonging to a common translate for nonzero parameter.
This condition is tested separately for each vector of the limiting space.
-/
@[expose] public section
noncomputable section
namespace TR31.Orbit
open Filter Topology Module
open Transfer (V)
variable {α : Type} {p n r : ℕ}

abbrev Wedge (p n : ℕ) := ↥(⋀[ℂ]^p (V n))

def Near (y : ℂ → Wedge p n) : Prop :=
  ∀ i, ContinuousAt (fun t => wedgeCoordinates ℂ p n (y t) i) 0

def Approaches (S U : Space p n) : Prop :=
  ∃ g : ℂ → Auto n, ∀ x ∈ S, ∃ y : ℂ → Wedge p n,
    Near y ∧ y 0=x ∧ ∀ t, t ≠ 0 → y t ∈ move (g t) U

lemma Near.add {y z : ℂ → Wedge p n} (hy : Near y) (hz : Near z) :
    Near (fun t => y t + z t) := by
  intro i
  simp only [map_add,Pi.add_apply]
  exact (hy i).add (hz i)

lemma near_const (x : Wedge p n) : Near (fun _ => x) := fun _ => continuousAt_const

lemma near_linear (x y : Wedge p n) : Near (fun t => x+t • y) := by
  apply (near_const x).add
  intro i
  simp only [map_smul,Pi.smul_apply,smul_eq_mul]
  exact continuousAt_id.mul continuousAt_const

lemma Near.move {y : ℂ → Wedge p n} (hy : Near y) (g : Auto n) :
    Near (fun t => exteriorPower.map p g.toLinearMap (y t)) := by
  let c := wedgeCoordinates ℂ p n
  let f := c.toLinearMap.comp ((exteriorPower.map p g.toLinearMap).comp c.symm.toLinearMap)
  have h : ContinuousAt (fun t => c (y t)) 0 := continuousAt_pi.mpr hy
  have he : ContinuousAt (fun t => c (exteriorPower.map p g.toLinearMap (y t))) 0 := by
    simpa [f,Function.comp_def] using f.continuous_of_finiteDimensional.continuousAt.comp h
  exact continuousAt_pi.mp he

lemma Approaches.of_le {S U : Space p n} (h : S ≤ U) : Approaches S U := by
  refine ⟨fun _ => LinearEquiv.refl _ _,fun x hx => ⟨fun _ => x,near_const _,rfl,?_⟩⟩
  intro _ _
  rw [move_one]
  exact h hx

lemma Approaches.translated {S U : Space p n} (h : Approaches S U) (g : Auto n) :
    Approaches (move g S) U := by
  obtain ⟨f,h⟩ := h
  refine ⟨fun t => (f t).trans g,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,h₀,ht⟩ := h x hx
  refine ⟨_,hy.move g,by rw [h₀],?_⟩
  intro t hn
  rw [← move_trans]
  exact Submodule.mem_map_of_mem (ht t hn)

lemma rank_open {ι κ : Type} [Fintype ι] [Fintype κ]
    (M : ℂ → Matrix ι κ ℂ) (hc : ∀ i j, ContinuousAt (fun t => M t i j) 0) :
    ∃ t : ℂ, t ≠ 0 ∧ (M 0).rank ≤ (M t).rank := by
  obtain ⟨r,c,h⟩ := exists_minor_of_rank (M 0)
  have ht : ContinuousAt (fun t => (M t).submatrix r c) 0 :=
    continuousAt_pi.mpr (fun i => continuousAt_pi.mpr (fun j => hc _ _))
  have hd : ContinuousAt (fun t => ((M t).submatrix r c).det) 0 :=
    continuous_id.matrix_det.continuousAt.comp ht
  have hm : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ((M t).submatrix r c).det ≠ 0 :=
    (hd.eventually_ne h).filter_mono nhdsWithin_le_nhds
  have hx : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t,ht,hdet⟩ := (hx.and hm).exists
  exact ⟨t,ht,by simpa only [Matrix.rank_of_det_ne_zero hdet,Fintype.card_fin] using
    (M t).rank_submatrix_le r c⟩

lemma rank_limit (S : Space p n) (U : ℂ → Space p n)
    (h : ∀ x ∈ S, ∃ y : ℂ → Wedge p n, Near y ∧ y 0=x ∧ ∀ t, t ≠ 0 → y t ∈ U t) :
    ∃ t : ℂ, t ≠ 0 ∧ finrank ℂ S ≤ finrank ℂ (U t) := by
  let c := wedgeCoordinates ℂ p n
  obtain ⟨b,hb⟩ := basis_span S
  change Submodule.span ℂ (Set.range b) = S.map c.toLinearMap at hb
  have hv (i) : c.symm (b i) ∈ S := by
    have hm : b i ∈ S.map c.toLinearMap := by rw [← hb]; exact Submodule.subset_span ⟨i,rfl⟩
    obtain ⟨x,hx,he⟩ := hm
    simpa [← he] using hx
  have hw (i) := h _ (hv i)
  choose y hy h₀ ht using hw
  let M (t : ℂ) : Matrix (Rows p n) (Rows p n) ℂ := Matrix.of fun i j => c (y j t) i
  have hr : (M 0).rank = finrank ℂ S := by
    have he : (M 0).col = b := by
      ext j i
      simp [M,Matrix.col,h₀]
    rw [← Matrix.finrank_span_range_col,he,hb,c.finrank_map_eq]
  obtain ⟨t,hne,hm⟩ := rank_open M (fun i j => hy j i)
  refine ⟨t,hne,hr.symm.le.trans (hm.trans ?_)⟩
  rw [← Matrix.finrank_span_range_col,← c.finrank_map_eq (U t)]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact ⟨_,ht j t hne,rfl⟩

theorem Good.limit {S U : α → Space p n} (h : Good S r)
    (hs : ∀ i, Approaches (S i) (U i)) : Good U r := by
  obtain ⟨g,hg⟩ := h
  have hall (i) := (hs i).translated (g i)
  unfold Approaches at hall
  choose f hf using hall
  let W (t) := Span U (fun i => f i t)
  have ha : ∀ x ∈ Span S g, ∃ y : ℂ → Wedge p n,
      Near y ∧ y 0=x ∧ ∀ t, t ≠ 0 → y t ∈ W t := by
    intro x hx
    refine Submodule.iSup_induction _ (motive:=fun x => ∃ y : ℂ → Wedge p n,
      Near y ∧ y 0=x ∧ ∀ t, t ≠ 0 → y t ∈ W t) hx ?_ ?_ ?_
    · intro i x hxi
      obtain ⟨y,hy,h₀,ht⟩ := hf i x hxi
      exact ⟨y,hy,h₀,fun t hne => Submodule.mem_iSup_of_mem i (ht t hne)⟩
    · exact ⟨fun _ => 0,near_const _,rfl,fun t _ => (W t).zero_mem⟩
    · rintro x y ⟨z,hz,hx,hz'⟩ ⟨v,hv,hy,hv'⟩
      exact ⟨_,hz.add hv,by rw [hx,hy],fun t hn => (W t).add_mem (hz' t hn) (hv' t hn)⟩
  obtain ⟨t,_,hr⟩ := rank_limit _ _ ha
  exact ⟨_,hg.trans hr⟩

#print axioms Good.limit
end TR31.Orbit

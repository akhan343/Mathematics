import TR05.RankTwo
import TR05.Ordinary

/-! A combinatorial sufficient condition in any order. At the chosen
centres the ordinary tangent columns are coordinate vectors. Their
supports miss a detecting set for the confluent block. -/
noncomputable section
set_option autoImplicit false
open NLA.Statements.TR06 NLA.Proofs.TR06 TR05.Cubic
namespace TR05.Packing
variable {d k : ℕ} {n : Fin d → ℕ} (q : Entry n) (c : Fin k → Entry n)
variable (j₀ : Fin d)

abbrev Aux := WithLp 2 (RankTwo.Param q × Ordinary.Param c)
private abbrev auxEquiv :=
  WithLp.prodContinuousLinearEquiv 2 ℝ (RankTwo.Param q) (Ordinary.Param c)

private def left : Aux q c →L[ℝ] RankTwo.Param q :=
  (ContinuousLinearMap.fst ℝ _ _).comp (auxEquiv q c).toContinuousLinearMap
private def right : Aux q c →L[ℝ] Ordinary.Param c :=
  (ContinuousLinearMap.snd ℝ _ _).comp (auxEquiv q c).toContinuousLinearMap

def data : Data n k (Aux q c) where
  anchor := j₀
  q := q
  x y := (RankTwo.data q j₀).x (left q c y)
  v y := (RankTwo.data q j₀).v (left q c y)
  a y := (RankTwo.data q j₀).a (left q c y)
  other i y := Ordinary.factors c j₀ i (right q c y)
  hx _y j := (RankTwo.data q j₀).hx _ j
  hv _y j := (RankTwo.data q j₀).hv _ j
  sx j i := ((RankTwo.data q j₀).sx j i).comp (left q c).contDiff
  sv j i := ((RankTwo.data q j₀).sv j i).comp (left q c).contDiff
  sa := (RankTwo.data q j₀).sa.comp (left q c).contDiff
  so i j a := (Ordinary.factors_smooth c j₀ i j a).comp (right q c).contDiff

private def first : (ℝ × Aux q c) →L[ℝ] (ℝ × RankTwo.Param q) :=
  (ContinuousLinearMap.fst ℝ _ _).prod ((left q c).comp (ContinuousLinearMap.snd ℝ _ _))
private def rest : (ℝ × Aux q c) →L[ℝ] Ordinary.Param c :=
  (right q c).comp (ContinuousLinearMap.snd ℝ _ _)

private theorem chart_add :
    (data q c j₀).chart = ((RankTwo.data q j₀).chart ∘ first q c) +
      (Ordinary.ordinary c j₀ ∘ rest q c) := by
  funext z
  ext a
  simp only [Function.comp_apply, Pi.add_apply, PiLp.add_apply, Data.chart,
    PiLp.toLp_apply, Fintype.sum_empty,add_zero,Ordinary.ordinary,
    WithLp.ofLp_sum,Finset.sum_apply]
  rfl

private theorem sum_rule {A B C D : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup D] [NormedSpace ℝ D] {f : A → D} {g : B → D}
    (p : C →L[ℝ] A) (q : C →L[ℝ] B)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (w : C) :
    fderiv ℝ ((f ∘ p) + (g ∘ q)) 0 w = fderiv ℝ f 0 (p w) + fderiv ℝ g 0 (q w) := by
  have h₁ := ((hf.differentiable one_ne_zero (p 0)).hasFDerivAt.comp 0 p.hasFDerivAt)
  have h₂ := ((hg.differentiable one_ne_zero (q 0)).hasFDerivAt.comp 0 q.hasFDerivAt)
  have h := (h₁.add h₂).fderiv
  rw [map_zero,map_zero] at h
  exact congrArg (fun L => L w) h

private theorem diff_add (w : ℝ × Aux q c) :
    fderiv ℝ (data q c j₀).chart (0,0) w =
      fderiv ℝ (RankTwo.data q j₀).chart (0,0) (first q c w) +
      fderiv ℝ (Ordinary.ordinary c j₀) 0 (rest q c w) := by
  rw [chart_add]
  exact sum_rule (first q c) (rest q c) (RankTwo.data q j₀).smooth (Ordinary.smooth c j₀) w

/-- Hamming weight at least five leaves the first three shells intact. -/
theorem outside (hc : ∀ i, 5 ≤ (Finset.univ.filter fun a => c i a ≠ q a).card)
    (u : ∀ i, {j : Fin (n i) // j ≠ q i}) (l : List (Fin d)) (hl : l.length ≤ 3) :
    RankTwo.idx q u l ∉ Set.range (Ordinary.index c) := by
  rintro ⟨⟨i,z⟩,hz⟩
  have hk : l.toFinset.card ≤ 3 := l.toFinset_card_le.trans hl
  have hi := hc i
  cases z with
  | none =>
    have hs : (Finset.univ.filter fun a => c i a ≠ q a) ⊆ l.toFinset := by
      intro a ha
      apply List.mem_toFinset.mpr
      by_contra h
      exact (Finset.mem_filter.mp ha).2 (by
        simpa [RankTwo.idx,h] using congrFun hz a)
    have := Finset.card_le_card hs
    omega
  | some j =>
    have hs : (Finset.univ.filter fun a => c i a ≠ q a) ⊆ insert j.1 l.toFinset := by
      intro a ha
      by_cases h : a = j.1
      · exact Finset.mem_insert.mpr (.inl h)
      apply Finset.mem_insert.mpr
      right
      apply List.mem_toFinset.mpr
      by_contra hn
      exact (Finset.mem_filter.mp ha).2 (by
        simpa [RankTwo.idx,hn,Function.update_of_ne h] using congrFun hz a)
    have := (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
    omega

def Detects : Prop := ∀ w : ℝ × RankTwo.Param q,
    (∀ a, a ∉ Set.range (Ordinary.index c) →
      fderiv ℝ (RankTwo.data q j₀).chart (0,0) w a = 0) → w = 0

theorem injective_of_detects
    (hi : Function.Injective (Ordinary.index c)) (hdet : Detects q c j₀) :
    Function.Injective (fderiv ℝ (data q c j₀).chart (0,0)) := by
  intro x y h
  let w := x-y
  have hw : fderiv ℝ (data q c j₀).chart (0,0) w = 0 := by
    rw [show w = x-y from rfl,map_sub,h,sub_self]
  rw [diff_add] at hw
  have hf : first q c w = 0 := by
    apply hdet
    intro a ha
    have he := congrArg (fun z : Tensor n ℝ => z a) hw
    simpa only [PiLp.add_apply,Ordinary.deriv_vanish c j₀ _ _ ha,
      add_zero, PiLp.zero_apply] using he
  rw [hf,map_zero,zero_add] at hw
  have hr := Ordinary.injective c j₀ hi (hw.trans (map_zero _).symm)
  apply sub_eq_zero.mp
  change w = 0
  apply Prod.ext
  · have hfst := congrArg Prod.fst hf
    exact hfst
  · apply (auxEquiv q c).injective
    change (auxEquiv q c) w.2 = (auxEquiv q c) 0
    rw [map_zero]
    have hsnd := congrArg Prod.snd hf
    exact Prod.ext hsnd hr

theorem poleChart_of_detects (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hi : Function.Injective (Ordinary.index c)) (hdet : Detects q c j₀) :
    PoleChart (data q c j₀).chart (k+2) 0 := by
  apply (data q c j₀).poleChart _ _ (injective_of_detects q c j₀ hi hdet)
  · intro i
    change Outer (Ordinary.factors c j₀ i (right q c 0)) ≠ 0
    rw [map_zero]
    exact Ordinary.nonzero c j₀ i
  · rw [Module.finrank_prod,(auxEquiv q c).toLinearEquiv.finrank_eq,
      Module.finrank_prod,Ordinary.finrank]
    have h := (RankTwo.poleChart q j₀ hd hn).1
    rw [Module.finrank_prod] at h
    unfold ManifoldDimension at *
    rw [← add_assoc,h,add_mul,add_comm]

theorem poleChart (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hi : Function.Injective (Ordinary.index c))
    (hc : ∀ i, 5 ≤ (Finset.univ.filter fun a => c i a ≠ q a).card) :
    PoleChart (data q c j₀).chart (k+2) 0 := by
  apply poleChart_of_detects q c j₀ hd hn hi
  intro w hw
  apply RankTwo.low_zero_imp q j₀ hd hn
  intro u l _ hl
  exact hw _ (outside q c hc u l hl)

end TR05.Packing

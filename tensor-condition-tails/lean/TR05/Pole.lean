import TR05.Condition

/-! A square-parameter chart with a simple pole in one recovered entry.
The factors need only be differentiable along one-dimensional sections. -/
noncomputable section
set_option autoImplicit false
open scoped ENNReal Topology MeasureTheory
open MeasureTheory NLA.Statements.TR06 NLA.Proofs.TR06 Filter Set
namespace TR05
variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {F : ℝ × Y → Tensor n ℝ}

/-- A local lift of a square-parameter curve by actual outer products. -/
def PoleAt (F : ℝ × Y → Tensor n ℝ) (r : ℕ) (t : ℝ) (y : Y) : Prop :=
  ∃ (b : Fin r → ℝ → Model.FactorSpace d n) (i : Fin r) (q : Entry n) (c : ℝ),
    (∀ j, DifferentiableAt ℝ (b j) t) ∧
    (∀ j, Outer (b j t) ≠ 0) ∧
    (∀ᶠ z in 𝓝 t, (∑ j, Outer (b j z)) = F (z^2,y)) ∧
    (∀ᶠ z in 𝓝 t, Outer (b i z) q = z⁻¹ + c)

/-- One pivot forces cubic growth when the chart has speed O(t).
The right side is an absolute inverse-derivative condition number. -/
theorem pole_lower {t C : ℝ} {y : Y} (ht : 0 < t) (hp : PoleAt F r t y)
    (hd : DifferentiableAt ℝ F (t^2,y))
    (hne : fderiv ℝ F (t^2,y) (1,0) ≠ 0)
    (hc : ‖fderiv ℝ F (t^2,y) (1,0)‖ ≤ C) :
    (∃ a : Fin r → Tensor n ℝ, Decomposition (F (t^2,y)) a) ∧
    ENNReal.ofReal (1 / (2*C*t^3)) ≤ condition r (F (t^2,y)) := by
  obtain ⟨b,i,q,c,hb,hn,hf,he⟩ := hp
  let v := fun j => OuterVariation (b j t) (deriv (b j) t)
  let a := fun j => Outer (b j t)
  have ha : Decomposition (F (t^2,y)) a :=
    ⟨fun j => ⟨hn j,b j t,rfl⟩,hf.self_of_nhds⟩
  have hv (j : Fin r) : RankOneTangent (a j) (v j) :=
    ⟨b j t,deriv (b j) t,rfl,rfl⟩
  have hder (j : Fin r) : HasDerivAt (fun z => Outer (b j z)) (v j) t := by
    have hj := (Model.hasFDerivAt_pureTensor (b j t)).comp_hasDerivAt t (hb j).hasDerivAt
    rw [Model.outerDerivative_apply] at hj
    exact hj
  have hpiv : v i q = -1 / t^2 := by
    have hq := (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Entry n => ℝ) q).hasFDerivAt.comp_hasDerivAt t (hder i)
    have hid : HasDerivAt (fun z : ℝ => z⁻¹ + c) (-1/t^2) t :=
      ((hasDerivAt_id' t).inv ht.ne').add_const c
    exact hq.unique (hid.congr_of_eventuallyEq he)
  have hnorm : 1 / t^2 ≤ ‖pack v‖ := by
    have h : ‖v i q‖ ≤ ‖pack v‖ := PiLp.norm_apply_le (pack v) (i,q)
    rw [hpiv,Real.norm_eq_abs,abs_div,abs_neg,abs_one,abs_of_pos (sq_pos_of_pos ht)] at h
    exact h
  let w := fderiv ℝ F (t^2,y) (1,0)
  have hsum : (∑ j, v j) = (2*t) • w := by
    have hsq : HasDerivAt (fun z : ℝ => z^2) (2*t) t := by
      convert! (hasDerivAt_id' t).pow 2 using 1 <;> simp
    have hw : HasDerivAt (fun z => F (z^2,y)) ((2*t) • w) t := by
      have hf' := hd.hasFDerivAt.comp_hasDerivAt t (hsq.prodMk (hasDerivAt_const t y))
      rw [show (2*t,(0 : Y)) = (2*t) • ((1 : ℝ),(0 : Y)) by simp, map_smul] at hf'
      exact hf'
    exact (HasDerivAt.fun_sum (u := Finset.univ) (A := fun j z => Outer (b j z))
      (fun j _ => hder j)).unique (hw.congr_of_eventuallyEq hf)
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hne
  have hC : 0 < C := hpos.trans_le hc
  have hs : (∑ j, v j) ≠ 0 := by
    rw [hsum]
    exact smul_ne_zero (by positivity) hne
  refine ⟨⟨a,ha⟩, le_trans (ENNReal.ofReal_le_ofReal ?_) (condition_ge ha hv hs)⟩
  rw [hsum,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2*t)]
  calc
    _ = (1/t^2) / (2*t*C) := by field_simp
    _ ≤ _ := div_le_div₀ (norm_nonneg _) hnorm (by positivity) (by gcongr)

/-- The only rank test is at the limiting tensor, where the chart variable
is the square of the separation of the two escaping summands. -/
def PoleChart (F : ℝ × Y → Tensor n ℝ) (r : ℕ) (y₀ : Y) : Prop :=
  Module.finrank ℝ (ℝ × Y) = ManifoldDimension n r ∧
  ContDiffAt ℝ 1 F (0,y₀) ∧ Function.Injective (fderiv ℝ F (0,y₀)) ∧
  ∀ᶠ z : ℝ × Y in 𝓝 (0,y₀), 0 < z.1 → PoleAt F r z.1 z.2

end TR05

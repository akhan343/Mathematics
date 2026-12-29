import TR05.Tail

/-! A polynomial chart for every order and number of summands. Its limiting
rank is an ordinary injectivity test on a polynomial derivative. -/
noncomputable section
set_option autoImplicit false
open scoped Topology
open NLA.Statements.TR06 NLA.Proofs.TR06 Filter
namespace TR05.Cubic

/-- Even and odd parts of ∏ (aᵢ+t bᵢ), evaluated at s=t².
The odd part is divided by t before evaluation. -/
def parity {ι : Type} (a b : ι → ℝ) (s : ℝ) : List ι → ℝ × ℝ
  | [] => (1,0)
  | i::l => let u := parity a b s l
            (a i*u.1+s*b i*u.2, b i*u.1+a i*u.2)

theorem parity_eval {ι : Type} (a b : ι → ℝ) (t : ℝ) (l : List ι) :
    (parity a b (t^2) l).1 + t*(parity a b (t^2) l).2 =
      (l.map fun i => a i + t*b i).prod := by
  induction l with
  | nil => simp [parity]
  | cons i l ih => rw [List.map_cons,List.prod_cons,← ih,parity]; ring

variable {d k : ℕ} {n : Fin d → ℕ}
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem parity_smooth {ι : Type} (a b : Y → ι → ℝ) (s : Y → ℝ)
    (ha : ∀ i, ContDiff ℝ 1 fun z => a z i) (hb : ∀ i, ContDiff ℝ 1 fun z => b z i)
    (hs : ContDiff ℝ 1 s) (l : List ι) :
    ContDiff ℝ 1 (fun z => parity (a z) (b z) (s z) l) := by
  induction l with
  | nil => exact contDiff_const
  | cons i l ih =>
    simp only [parity]
    exact (((ha i).mul ih.fst).add ((hs.mul (hb i)).mul ih.snd)).prodMk
      (((hb i).mul ih.fst).add ((ha i).mul ih.snd))

def coeff (x v : Model.FactorSpace d n) (q : Entry n) (s : ℝ) : ℝ × ℝ :=
  parity (fun i => x i (q i)) (fun i => v i (q i)) s Finset.univ.toList

theorem coeff_eval (x v : Model.FactorSpace d n) (q : Entry n) (t : ℝ) :
    (coeff x v q (t^2)).1 + t*(coeff x v q (t^2)).2 =
      ∏ j, (x j (q j) + t*v j (q j)) := by
  unfold coeff
  rw [parity_eval,Finset.prod_map_toList]

/-- Product coordinates with an affine pivot for the moving pair. The
remaining k labels are the usual nonzero products near the test point. -/
structure Data (n : Fin d → ℕ) (k : ℕ) (Y : Type) [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] where
  anchor : Fin d
  q : Entry n
  x : Y → Model.FactorSpace d n
  v : Y → Model.FactorSpace d n
  a : Y → ℝ
  other : Fin k → Y → Model.FactorSpace d n
  hx : ∀ y j, x y j (q j) = 1
  hv : ∀ y j, v y j (q j) = 0
  sx : ∀ j i, ContDiff ℝ 1 fun y => x y j i
  sv : ∀ j i, ContDiff ℝ 1 fun y => v y j i
  sa : ContDiff ℝ 1 a
  so : ∀ l j i, ContDiff ℝ 1 fun y => other l y j i

namespace Data
variable (p : Data n k Y)

/-- The polynomial in s and the chart entries used for the minor test. -/
def chart (z : ℝ × Y) : Tensor n ℝ :=
  WithLp.toLp 2 (fun q : Entry n =>
    let u := coeff (p.x z.2) (p.v z.2) q z.1
    2*u.2 + 2*p.a z.2*u.1 + ∑ l, ∏ j, p.other l z.2 j (q j))

theorem smooth : ContDiff ℝ 1 p.chart := by
  apply (contDiff_piLp 2).mpr
  intro q
  have h : ContDiff ℝ 1 (fun z : ℝ × Y => coeff (p.x z.2) (p.v z.2) q z.1) :=
    parity_smooth (Y := ℝ × Y) (fun z i => p.x z.2 i (q i)) (fun z i => p.v z.2 i (q i)) Prod.fst
      (fun j => (p.sx j _).comp contDiff_snd) (fun j => (p.sv j _).comp contDiff_snd)
      contDiff_fst _
  refine ((contDiff_const.mul h.snd).add
    ((contDiff_const.mul (p.sa.comp contDiff_snd)).mul h.fst)).add ?_
  apply ContDiff.sum (f := fun l (z : ℝ × Y) => ∏ j, p.other l z.2 j (q j))
  intro l _
  apply contDiff_prod
  intro j _
  exact (p.so l j (q j)).comp contDiff_snd

def moving (y : Y) (t : ℝ) : Model.FactorSpace d n :=
  fun j i => (if j = p.anchor then t⁻¹ + p.a y else 1) *
    (p.x y j i + t*p.v y j i)

theorem moving_apply (y : Y) (t : ℝ) (q : Entry n) :
    Outer (p.moving y t) q =
      (t⁻¹+p.a y)*((coeff (p.x y) (p.v y) q (t^2)).1 +
        t*(coeff (p.x y) (p.v y) q (t^2)).2) := by
  rw [coeff_eval]
  change (∏ j, (if j = p.anchor then t⁻¹+p.a y else 1) * _) = _
  rw [Finset.prod_mul_distrib]
  simp

theorem pivot (y : Y) (t : ℝ) : Outer (p.moving y t) p.q = t⁻¹+p.a y := by
  rw [moving_apply,coeff_eval]
  simp [p.hx,p.hv]

theorem moving_diff (y : Y) {t : ℝ} (ht : t ≠ 0) :
    DifferentiableAt ℝ (p.moving y) t := by
  apply differentiableAt_pi.mpr
  intro j
  apply differentiableAt_pi.mpr
  intro i
  unfold moving
  split_ifs <;> fun_prop

def lift (y : Y) : Fin (k+2) → ℝ → Model.FactorSpace d n :=
  Fin.cons (p.moving y) (Fin.cons (fun z => p.moving y (-z)) (fun i _ => p.other i y))

theorem sum_lift (y : Y) {t : ℝ} (ht : t ≠ 0) :
    (∑ i, Outer (p.lift y i t)) = p.chart (t^2,y) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [lift,Fin.cons_zero,Fin.cons_succ]
  ext q
  simp only [PiLp.add_apply,WithLp.ofLp_sum,Finset.sum_apply,moving_apply,neg_sq,inv_neg]
  let u := coeff (p.x y) (p.v y) q (t^2)
  change (t⁻¹+p.a y)*(u.1+t*u.2)+((-t⁻¹+p.a y)*(u.1+-t*u.2)+
    ∑ i, Outer (p.other i y) q) =
    2*u.2 + 2*p.a y*u.1 + ∑ i, Outer (p.other i y) q
  field_simp
  ring

theorem pole (y : Y) {t : ℝ} (ht : 0 < t)
    (hl : t⁻¹ + p.a y ≠ 0) (hr : (-t)⁻¹ + p.a y ≠ 0)
    (ho : ∀ i, Outer (p.other i y) ≠ 0) :
    PoleAt p.chart (k+2) t y := by
  refine ⟨p.lift y,0,p.q,p.a y,?_,?_,?_,?_⟩
  · intro j
    refine Fin.cases (p.moving_diff y ht.ne') (fun i => ?_) j
    refine Fin.cases ?_ (fun _ => differentiableAt_const _) i
    exact (p.moving_diff y (neg_ne_zero.mpr ht.ne')).comp t differentiableAt_id.neg
  · intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · intro h
      exact hl ((p.pivot y t).symm.trans
        (congrArg (fun z : Tensor n ℝ => z p.q) h))
    · refine Fin.cases ?_ (fun l => ho l) i
      intro h
      exact hr ((p.pivot y (-t)).symm.trans
        (congrArg (fun z : Tensor n ℝ => z p.q) h))
  · filter_upwards [eventually_ne_nhds ht.ne'] with z hz using p.sum_lift y hz
  · exact Eventually.of_forall fun z => p.pivot y z

theorem poleChart (y₀ : Y)
    (hdim : Module.finrank ℝ (ℝ × Y) = ManifoldDimension n (k+2))
    (hi : Function.Injective (fderiv ℝ p.chart (0,y₀)))
    (ho : ∀ i, Outer (p.other i y₀) ≠ 0) : PoleChart p.chart (k+2) y₀ := by
  refine ⟨hdim,p.smooth.contDiffAt,hi,?_⟩
  have ha : Continuous (fun z : ℝ × Y => z.1*p.a z.2) :=
    continuous_fst.mul (p.sa.continuous.comp continuous_snd)
  have hother (i) : Continuous (fun z : ℝ × Y => Outer (p.other i z.2)) := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro q
    exact continuous_finsetProd _ (fun j _ => (p.so i j (q j)).continuous.comp continuous_snd)
  have hn : ∀ᶠ z : ℝ × Y in 𝓝 (0,y₀), ∀ i, Outer (p.other i z.2) ≠ 0 :=
    eventually_all.mpr fun i => (hother i).continuousAt.eventually_ne (ho i)
  have he := ha.continuousAt (x := ((0 : ℝ),y₀))
  filter_upwards [he.eventually_ne (y := -1) (by simp),he.eventually_ne (y := 1) (by simp),hn]
    with z hl hr ho' ht
  apply p.pole z.2 ht _ _ ho'
  · intro h
    apply hl
    change z.1*p.a z.2 = -1
    field_simp at h
    linarith
  · intro h
    apply hr
    change z.1*p.a z.2 = 1
    rw [inv_neg] at h
    field_simp at h
    linarith

end Data
end TR05.Cubic

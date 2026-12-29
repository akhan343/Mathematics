import TR05.Tail

/-! An explicit rank-two square chart in the binary three-mode format.
The seven auxiliary parameters are the three positions, three velocity
increments and the common amplitude offset. -/
noncomputable section
set_option autoImplicit false
open scoped Topology
open NLA.Statements.TR06 NLA.Proofs.TR06 Filter
namespace TR05

namespace Cube

abbrev dims : Fin 3 → ℕ := fun _ => 2
abbrev Param := EuclideanSpace ℝ (Fin 7)

def pos (j : Fin 3) : Fin 7 := ⟨j.val, by omega⟩
def vel (j : Fin 3) : Fin 7 := ⟨j.val + 3, by omega⟩

def X (y : Param) (j : Fin 3) (q : Fin 2) : ℝ :=
  if q = 0 then 1 else y (pos j)
def V (y : Param) (j : Fin 3) (q : Fin 2) : ℝ :=
  if q = 0 then 0 else 1 + y (vel j)

/-- The even sum of the two Laurent expressions, with s = t². -/
def poly (s a x y z u v w : ℝ) : ℝ :=
  2 * (a * x * y * z + u * y * z + x * v * z + x * y * w +
    s * (u * v * w + a * (u * v * z + u * y * w + x * v * w)))

def chart (p : ℝ × Param) : Tensor dims ℝ :=
  WithLp.toLp 2 fun q : Entry dims =>
    poly p.1 (p.2 6) (X p.2 0 (q 0)) (X p.2 1 (q 1)) (X p.2 2 (q 2))
      (V p.2 0 (q 0)) (V p.2 1 (q 1)) (V p.2 2 (q 2))

def signed (i : Fin 2) (t : ℝ) := if i = 0 then t else -t

def factors (y : Param) (i : Fin 2) (t : ℝ) : Model.FactorSpace 3 dims :=
  fun j q => (if j = 0 then (signed i t)⁻¹ + y 6 else 1) *
    (X y j q + signed i t * V y j q)

theorem pivot (y : Param) (i : Fin 2) (t : ℝ) :
    Outer (factors y i t) (fun _ => 0) = (signed i t)⁻¹ + y 6 := by
  simp [Outer, Fin.prod_univ_three, factors, X, V]

private theorem sum_poly (t a x y z u v w : ℝ) (ht : t ≠ 0) :
    (t⁻¹ + a) * (x+t*u) * (y+t*v) * (z+t*w) +
    ((-t)⁻¹ + a) * (x+ -t*u) * (y+ -t*v) * (z+ -t*w) =
    poly (t^2) a x y z u v w := by
  unfold poly
  field_simp
  ring

theorem sum_chart (y : Param) {t : ℝ} (ht : t ≠ 0) :
    ∑ i : Fin 2, Outer (factors y i t) = chart (t^2,y) := by
  apply PiLp.ext
  intro q
  rw [Fin.sum_univ_two]
  simpa only [PiLp.add_apply, PiLp.toLp_apply, Outer, Fin.prod_univ_three, factors, signed, chart,
    ite_true, ite_false, one_ne_zero, show (2 : Fin 3) ≠ 0 by decide, one_mul]
    using sum_poly t (y 6) (X y 0 (q 0)) (X y 1 (q 1)) (X y 2 (q 2))
      (V y 0 (q 0)) (V y 1 (q 1)) (V y 2 (q 2)) ht

theorem differentiable_factors (y : Param) (i : Fin 2) {t : ℝ} (ht : t ≠ 0) :
    DifferentiableAt ℝ (factors y i) t := by
  apply differentiableAt_pi.mpr
  intro j
  apply differentiableAt_pi.mpr
  intro q
  have hd : DifferentiableAt ℝ (signed i) t := by
    unfold signed
    by_cases h : i = 0 <;> simp only [h, ite_true, ite_false] <;> fun_prop
  have hn : signed i t ≠ 0 := by unfold signed; split <;> simp [ht]
  unfold factors
  have hp : DifferentiableAt ℝ (fun x => X y j q + signed i x * V y j q) t :=
    (hd.mul_const _).const_add _
  by_cases h : j = 0
  · simp only [ite_eq_left h]
    exact ((hd.inv hn).add_const _).mul hp
  · simp only [ite_eq_right h,one_mul]
    exact hp

theorem lifts :
    ∀ᶠ z : ℝ × Param in 𝓝 (0,0), 0 < z.1 → PoleAt chart 2 z.1 z.2 := by
  have h₁ : ∀ᶠ z : ℝ × Param in 𝓝 (0,0), 1 + z.1 * z.2 6 ≠ 0 :=
    (show ContinuousAt (fun z : ℝ × Param => 1 + z.1 * z.2 6) (0,0) by fun_prop).eventually_ne
      (by simp)
  have h₂ : ∀ᶠ z : ℝ × Param in 𝓝 (0,0), 1 + -z.1 * z.2 6 ≠ 0 :=
    (show ContinuousAt (fun z : ℝ × Param => 1 + -z.1 * z.2 6) (0,0) by fun_prop).eventually_ne
      (by simp)
  filter_upwards [h₁,h₂] with z h₁ h₂ ht
  refine ⟨factors z.2,0,fun _ => 0,z.2 6,fun i => differentiable_factors _ i ht.ne',?_,?_,?_⟩
  · intro i he
    have h : (signed i z.1)⁻¹ + z.2 6 = 0 := by
      rw [← pivot, he]
      rfl
    have hn : signed i z.1 ≠ 0 := by unfold signed; split <;> simp [ht.ne']
    have hx : 1 + signed i z.1 * z.2 6 = 0 := by
      simpa [mul_add, hn] using congrArg (fun x => signed i z.1 * x) h
    unfold signed at hx
    split at hx
    · exact h₁ hx
    · exact h₂ hx
  · filter_upwards [eventually_ne_nhds ht.ne'] with t ht'
    exact sum_chart z.2 ht'
  · exact Eventually.of_forall fun _ => pivot _ 0 _

theorem smooth : ContDiff ℝ 1 chart := by
  apply contDiff_euclidean.mpr
  intro q
  have hX (j : Fin 3) : ContDiff ℝ 1 (fun p : ℝ × Param => X p.2 j (q j)) := by
    by_cases h : q j = 0 <;> simp only [X,h,ite_false,ite_true] <;> fun_prop
  have hV (j : Fin 3) : ContDiff ℝ 1 (fun p : ℝ × Param => V p.2 j (q j)) := by
    by_cases h : q j = 0 <;> simp only [V,h,ite_false,ite_true] <;> fun_prop
  simp only [chart, PiLp.toLp_apply, poly]
  fun_prop (disch := first | apply hX | apply hV)

def dx (p : Param) (j : Fin 3) (q : Fin 2) : ℝ :=
  if q = 0 then 0 else p (pos j)

def dv (p : Param) (j : Fin 3) (q : Fin 2) : ℝ :=
  if q = 0 then 0 else p (vel j)

private theorem dx_line (p : Param) (j : Fin 3) (q : Fin 2) :
    HasDerivAt (fun t : ℝ => X (t • p) j q) (dx p j q) 0 := by
  by_cases h : q = 0
  · simpa [X,dx,h] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  · simpa [X,dx,h] using (hasDerivAt_id' (0 : ℝ)).mul_const (p (pos j))

private theorem dv_line (p : Param) (j : Fin 3) (q : Fin 2) :
    HasDerivAt (fun t : ℝ => V (t • p) j q) (dv p j q) 0 := by
  by_cases h : q = 0
  · simpa [V,dv,h] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simpa [V,dv,h] using ((hasDerivAt_id' (0 : ℝ)).mul_const (p (vel j))).const_add 1

def firstOrder (s a x y z u v w x' y' z' u' v' w' : ℝ) : ℝ :=
  2 * (a * x * y * z + ((u' * y + u * y') * z + u * y * z') +
    ((x' * v + x * v') * z + x * v * z') +
    ((x' * y + x * y') * w + x * y * w') + s * (u * v * w))

def jet (p : ℝ × Param) (q : Entry dims) : ℝ :=
  firstOrder p.1 (p.2 6) (X 0 0 (q 0)) (X 0 1 (q 1)) (X 0 2 (q 2))
    (V 0 0 (q 0)) (V 0 1 (q 1)) (V 0 2 (q 2))
    (dx p.2 0 (q 0)) (dx p.2 1 (q 1)) (dx p.2 2 (q 2))
    (dv p.2 0 (q 0)) (dv p.2 1 (q 1)) (dv p.2 2 (q 2))

private theorem line_deriv (p : ℝ × Param) (q : Entry dims) :
    HasDerivAt (fun t : ℝ => chart (t • p) q) (jet p q) 0 := by
  have hs := (hasDerivAt_id' (0 : ℝ)).mul_const p.1
  have ha := (hasDerivAt_id' (0 : ℝ)).mul_const (p.2 6)
  have hx := dx_line p.2 0 (q 0)
  have hy := dx_line p.2 1 (q 1)
  have hz := dx_line p.2 2 (q 2)
  have hu := dv_line p.2 0 (q 0)
  have hv := dv_line p.2 1 (q 1)
  have hw := dv_line p.2 2 (q 2)
  have h0 := ((ha.fun_mul hx).fun_mul hy).fun_mul hz
  have h1 := (hu.fun_mul hy).fun_mul hz
  have h2 := (hx.fun_mul hv).fun_mul hz
  have h3 := (hx.fun_mul hy).fun_mul hw
  have h4 := ((hu.fun_mul hv).fun_mul hz).fun_add ((hu.fun_mul hy).fun_mul hw)
  have h5 := h4.fun_add ((hx.fun_mul hv).fun_mul hw)
  have h6 := hs.fun_mul (((hu.fun_mul hv).fun_mul hw).fun_add (ha.fun_mul h5))
  have h := ((((h0.fun_add h1).fun_add h2).fun_add h3).fun_add h6).const_mul 2
  simpa only [chart, PiLp.toLp_apply, poly, jet, firstOrder, Prod.smul_fst, Prod.smul_snd,
    PiLp.smul_apply, smul_eq_mul, zero_smul, zero_mul, zero_add, add_zero, one_mul] using h

theorem deriv_entry (p : ℝ × Param) (q : Entry dims) :
    fderiv ℝ chart (0,0) p q = jet p q := by
  have hl : HasDerivAt (fun t : ℝ => t • p) p 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const p
  have hc : HasFDerivAt chart (fderiv ℝ chart (0,0)) ((0 : ℝ) • p) := by
    rw [zero_smul]
    exact (smooth.differentiable one_ne_zero _).hasFDerivAt
  have he := (EuclideanSpace.proj (𝕜 := ℝ) q).hasFDerivAt.comp_hasDerivAt 0
    (hc.comp_hasDerivAt 0 hl)
  exact he.unique (line_deriv p q)

private theorem three_sums {a b c : ℝ} (h : b + a = 0) (k : c + a = 0) (l : c + b = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · linarith
  · constructor <;> linarith

private theorem jet_injective (p : ℝ × Param) (h : ∀ q, jet p q = 0) : p = 0 := by
  have h000 := h ![(0 : Fin 2),0,0]
  have h100 := h ![(1 : Fin 2),0,0]
  have h010 := h ![(0 : Fin 2),1,0]
  have h001 := h ![(0 : Fin 2),0,1]
  have h110 := h ![(1 : Fin 2),1,0]
  have h101 := h ![(1 : Fin 2),0,1]
  have h011 := h ![(0 : Fin 2),1,1]
  have h111 := h ![(1 : Fin 2),1,1]
  simp [jet, firstOrder, X, V, dx, dv, pos, vel] at h000 h100 h010 h001 h110 h101 h011 h111
  obtain ⟨h0,h1,h2⟩ := three_sums h110 h101 h011
  apply Prod.ext
  · exact h111
  · apply PiLp.ext
    intro i
    change p.2 i = 0
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h100
    · exact h010
    · exact h001
    · exact h000

theorem injective : Function.Injective (fderiv ℝ chart (0,0)) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  apply jet_injective p
  intro q
  rw [← deriv_entry, hp]
  rfl

theorem poleChart : PoleChart chart 2 0 := by
  refine ⟨?_,smooth.contDiffAt,injective,lifts⟩
  simp [Module.finrank_prod, Param, ManifoldDimension, dims]

/-! Generic complex uniqueness. For a rank-two tensor with invertible
first slice, both summands must have nonzero first slice. Their two slice
ratios are the roots of the characteristic polynomial of the pencil.
A nonzero diagonal minor forces the roots to be distinct. Subtracting a
root times the first slice from the second then isolates one summand.
The two explicit witness slices are I and diag(0,1). -/

abbrev Ctensor := Tensor dims ℂ
abbrev Plane := Fin 2 → Fin 2 → ℂ

def slice (k : Fin 2) (A : Ctensor) : Plane :=
  fun i j => A ![k,i,j]

def det (X : Plane) : ℂ := X 0 0 * X 1 1 - X 0 1 * X 1 0

def minor (A : Ctensor) : ℂ :=
  slice 0 A 0 0 * slice 1 A 1 1 - slice 1 A 0 0 * slice 0 A 1 1

private theorem slice_add (k : Fin 2) (A B : Ctensor) :
    slice k (A+B) = slice k A + slice k B := rfl

private theorem slice_eq {A B : Ctensor} (h : slice 0 A = slice 0 B)
    (h' : slice 1 A = slice 1 B) : A = B := by
  apply PiLp.ext
  intro q
  have hh (k : Fin 2) : slice k A = slice k B := by fin_cases k <;> assumption
  have he : ![q 0, q 1, q 2] = q := by
    funext i
    fin_cases i <;> rfl
  have hx := congrFun (congrFun (hh (q 0)) (q 1)) (q 2)
  unfold slice at hx
  rw [he] at hx
  exact hx

private theorem slice_det_zero {X : Ctensor} (h : RankOne X) :
    det (slice 0 X) = 0 := by
  obtain ⟨_,a,rfl⟩ := h
  simp [det, slice, Outer, Fin.prod_univ_three]
  ring

private theorem slice_ratio {A X Y : Ctensor} (hd : det (slice 0 A) ≠ 0)
    (hx : RankOne X) (hy : RankOne Y) (hs : X + Y = A) :
    ∃ a : ℂ, slice 1 X = a • slice 0 X := by
  obtain ⟨_,f,rfl⟩ := hx
  have hn : f 0 0 ≠ 0 := by
    intro h
    have hz : slice 0 (Outer f) = 0 := by
      funext i j
      simp [slice, Outer, Fin.prod_univ_three, h]
    rw [← hs, slice_add, hz, zero_add] at hd
    exact hd (slice_det_zero hy)
  refine ⟨f 0 1 / f 0 0, ?_⟩
  funext i j
  simp [slice, Outer, Fin.prod_univ_three]
  field_simp

private theorem det_mix {X Y : Plane} (h : det X = 0) (h' : det Y = 0) (a b : ℂ) :
    det (a • X + b • Y) = a*b*det (X+Y) := by
  calc
    _ = a*b*det (X+Y) + (a^2-a*b)*det X + (b^2-a*b)*det Y := by
      simp [det]
      ring
    _ = _ := by rw [h,h']; ring

private structure Split (A X Y : Ctensor) (a b : ℂ) : Prop where
  sum : X + Y = A
  ratioX : slice 1 X = a • slice 0 X
  ratioY : slice 1 Y = b • slice 0 Y
  detX : det (slice 0 X) = 0
  detY : det (slice 0 Y) = 0

private theorem split_of_decomp {A : Ctensor} {f : Fin 2 → Ctensor}
    (hd : det (slice 0 A) ≠ 0) (h : Decomposition A f) :
    ∃ a b : ℂ, Split A (f 0) (f 1) a b := by
  have hs := (Fin.sum_univ_two f).symm.trans h.2
  obtain ⟨a,ha⟩ := slice_ratio hd (h.1 0) (h.1 1) hs
  obtain ⟨b,hb⟩ := slice_ratio hd (h.1 1) (h.1 0) ((add_comm _ _).trans hs)
  exact ⟨a,b,hs,ha,hb,slice_det_zero (h.1 0),slice_det_zero (h.1 1)⟩

section
variable {A X Y U W : Ctensor} {a b c d : ℂ}

private theorem Split.swap (h : Split A X Y a b) : Split A Y X b a :=
  ⟨(add_comm _ _).trans h.sum,h.ratioY,h.ratioX,h.detY,h.detX⟩

private theorem Split.distinct (h : Split A X Y a b) (hm : minor A ≠ 0) : a ≠ b := by
  intro e
  have hlin : slice 1 A = b • slice 0 A := by
    rw [← h.sum, slice_add, slice_add, h.ratioX, h.ratioY, e, smul_add]
  apply hm
  unfold minor
  rw [hlin]
  simp
  ring

private theorem Split.pencil (h : Split A X Y a b) (z : ℂ) :
    slice 1 A - z • slice 0 A =
      (a-z) • slice 0 X + (b-z) • slice 0 Y := by
  rw [← h.sum,slice_add,slice_add,h.ratioX,h.ratioY,smul_add,sub_smul,sub_smul]
  abel

private theorem Split.characteristic (h : Split A X Y a b) (z : ℂ) :
    det (slice 1 A - z • slice 0 A) = (a-z)*(b-z)*det (slice 0 A) := by
  rw [h.pencil,det_mix h.detX h.detY,← slice_add, h.sum]

private theorem Split.matching (h : Split A X Y a b) (g : Split A U W c d)
    (hd : det (slice 0 A) ≠ 0) : a = c ∨ a = d := by
  have he := (g.characteristic a).symm.trans (h.characteristic a)
  rw [sub_self, zero_mul, zero_mul] at he
  rcases mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hd) with h' | h'
  · exact Or.inl (sub_eq_zero.mp h').symm
  · exact Or.inr (sub_eq_zero.mp h').symm

private theorem Split.recover (h : Split A X Y a b) (g : Split A U W a b)
    (hn : a ≠ b) : X = U ∧ Y = W := by
  have he := (h.pencil b).symm.trans (g.pencil b)
  simp only [sub_self,zero_smul,add_zero,smul_right_inj (sub_ne_zero.mpr hn)] at he
  have hx : X = U := slice_eq he (by rw [h.ratioX,g.ratioX,he])
  exact ⟨hx,add_left_cancel (a := X) (h.sum.trans (by rw [hx,g.sum]))⟩
end

theorem unique {A : Ctensor} (hd : det (slice 0 A) ≠ 0) (hm : minor A ≠ 0) :
    UniqueSummands 2 A := by
  intro f g hf hg
  obtain ⟨a,b,h⟩ := split_of_decomp hd hf
  obtain ⟨c,d,k⟩ := split_of_decomp hd hg
  have hn := h.distinct hm
  have hb := h.swap.matching k hd
  rcases h.matching k hd with h' | h'
  · subst c
    have h' := hb.resolve_left hn.symm
    subst d
    obtain ⟨h0,h1⟩ := h.recover k hn
    refine ⟨Equiv.refl _, ?_⟩
    intro i
    fin_cases i
    · exact h0
    · exact h1
  · subst d
    have h' := hb.resolve_right hn.symm
    subst c
    obtain ⟨h0,h1⟩ := h.recover k.swap hn
    refine ⟨Equiv.swap 0 1, ?_⟩
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h1

def witnessFactors (i : Fin 2) : (j : Fin 3) → Fin (dims j) → ℂ :=
  fun j k => if (j = 0 ∧ k = 0) ∨ k = i then 1 else 0

def witnessPair (i : Fin 2) : Ctensor := Outer (witnessFactors i)

def witness : Ctensor := witnessPair 0 + witnessPair 1

private theorem witness_rankOne (i : Fin 2) : RankOne (witnessPair i) := by
  refine ⟨?_,witnessFactors i,rfl⟩
  intro hz
  have h : witnessPair i ![i,i,i] = 1 := by
    simp [witnessPair,Outer,witnessFactors,Fin.prod_univ_three]
  rw [hz] at h
  exact zero_ne_one (α := ℂ) h

private theorem witness_good : det (slice 0 witness) ≠ 0 ∧ minor witness ≠ 0 := by
  simp [witness, witnessPair, det, minor, slice, Outer, witnessFactors, Fin.prod_univ_three]

private theorem witness_rank : ExactRank 2 witness := by
  refine ⟨⟨witnessPair,witness_rankOne,Fin.sum_univ_two witnessPair⟩,?_⟩
  rintro s hs ⟨g,hg,he⟩
  have hd := witness_good.1
  rw [← he] at hd
  interval_cases s
  · simp [slice, det] at hd
  · rw [Fin.sum_univ_one] at hd
    exact hd (slice_det_zero (hg 0))

def openPolynomial : MvPolynomial (Entry dims) ℂ :=
  let w := fun k i j : Fin 2 => MvPolynomial.X (R := ℂ) (σ := Entry dims) ![k,i,j]
  (w 0 0 0 * w 0 1 1 - w 0 0 1 * w 0 1 0) *
    (w 0 0 0 * w 1 1 1 - w 1 0 0 * w 0 1 1)

theorem eval_openPolynomial (A : Ctensor) :
    MvPolynomial.eval (fun q => A q) openPolynomial = det (slice 0 A) * minor A := by
  simp [openPolynomial,det,minor,slice]

theorem generic : GenericComplexIdentifiable dims 2 := by
  refine ⟨openPolynomial,⟨witness,witness_rank,?_⟩,?_⟩
  · rw [eval_openPolynomial]
    exact mul_ne_zero witness_good.1 witness_good.2
  · intro A _ h
    rw [eval_openPolynomial] at h
    exact unique (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)

end Cube

theorem cube_infiniteMean (hg : GenericComplexIdentifiable Cube.dims 2) :
    InfiniteMean Cube.dims 2 :=
  Cube.poleChart.infiniteMean (by decide) (by intro j; exact Nat.zero_lt_succ 1) le_rfl hg

theorem cube_thickTail : ThickTail Cube.dims 2 :=
  Cube.poleChart.thickTail (by decide) (by intro j; exact Nat.zero_lt_succ 1) le_rfl Cube.generic

theorem cube_infiniteMean_unconditional : InfiniteMean Cube.dims 2 :=
  cube_infiniteMean Cube.generic

end TR05

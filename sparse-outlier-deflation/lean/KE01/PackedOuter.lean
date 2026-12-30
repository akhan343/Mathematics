import KE01.RobustPower
import KE01.PackedSolve
import KE01.FastEmbed
import KE01.CoordinateRate

/-! # Adaptive outer algorithm with a precomputed packed correction

This module is an interface theorem. The fixed implementation supplies
the shifted and physical solve estimates off a small set of Walsh draws
and two uniform charges. All sign tests, sparse operations, stopping,
normalization, trial count, and the fallback branch are handled here.
-/
noncomputable section
open Matrix Finset
open scoped Classical
namespace KE01.TracePower.PackedOuter
open Power Stack Recursive
variable {n j k q0 : ℕ} {U ω κ ε : ℝ} {A : Mat n}

abbrev Pack := ∀ {n : ℕ}, Early.Params n → FastEmbed.Ω n → Work (Vec n → Work (Vec n))

def Good (p : Early.Params n) (q : Vec n → Work (Vec n)) : Prop :=
  let s := scale n p.l
  (∀ v, len2 (s • (Doubling.apply p.A q s p.κ p.L v).val -
      s • ((Switch.primal p.A s)⁻¹ *ᵥ v)) ≤ (1/2^(200*p.L))^2*len2 v) ∧
  (s ≤ sv p.A (n-1)^2 →
    p.d.Correct (Doubling.apply p.A q 0 p.κ p.L (p.Aᵀ *ᵥ p.d.b)).val)

/-- The contract to be proved for the actual implementation. Cost
inequalities quantify over every outcome, including failed embeddings. -/
structure Spec (pack : Pack) (U : ℝ) (q0 : ℕ) (ω : ℝ) : Prop where
  hU : 10^8 ≤ U
  hq : 2 ≤ q0
  hω : 2 ≤ ω
  correct : ∀ {n} (p : Early.Params n), ∃ bad : Finset (FastEmbed.Ω n),
    (∑ w ∈ bad, (FastEmbed.law n p.k p.L).mass w) ≤ allowance p.L ∧
    ∀ w ∉ bad, Good p (pack p w).val
  setup : ∀ {n} (p : Early.Params n) (w : FastEmbed.Ω n),
    ((pack p w).ops:ℝ) ≤ U*(p.L:ℝ)^q0*((nnz p.A:ℝ)+(p.k:ℝ)^ω)
  action : ∀ {n} (p : Early.Params n) (w : FastEmbed.Ω n) (x : Vec n),
    (((pack p w).val x).ops:ℝ) ≤ U*(p.L:ℝ)^q0*(nnz p.A:ℝ)

variable {pack : Pack}

abbrev Draw (p : Early.Params n) := FastEmbed.Ω n × (Fin (1000*p.L) → Fin n → Bool)

def law (p : Early.Params n) : History (Draw p) :=
  branch (FastEmbed.law n p.k p.L) (fun _ => draws (1000*p.L) n)

theorem full (p : Early.Params n) : totalMass (law p) = 1 := by
  refine (branch_total _ _ ?_).trans (FastEmbed.total _ _ _)
  intro _
  simp [totalMass,History.avg,draws]

/-- Reserve all fair coins, the sampling exponent calculation, divisions
and comparisons for the scale and accuracy clocks, and coordinate handling.
The sketch uses at most 2L bits and one sign per padded coordinate. -/
def overhead (p : Early.Params n) : ℕ :=
  (FastEmbed.setup n p.k p.L).ops + (2*p.L+1)*FastEmbed.order n +
  (1000*p.L)*n + 10000*p.L*(nnz p.A)

/-- Produce one advance bit, one candidate, and its physical residual bit.
Both solves reuse the same preprocessed callback. Computing both outcomes
even on a continuing path simplifies worst-case charging. -/
def check (pack : Pack) (p : Early.Params n) (z : Draw p) : Work (Prop × Vec n × Prop) :=
  let s := scale n p.l
  let c := pack p z.1
  let f := RobustPower.scaled s (Doubling.apply p.A c.val s p.κ p.L)
  let t := RobustPower.test p.A f s p.L z.2
  let b := mv p.Aᵀ p.d.b
  let y := Doubling.apply p.A c.val 0 p.κ p.L b.val
  let u := mv p.A y.val
  ⟨(t.val,y.val,len2 (u.val-p.d.b) ≤ p.d.ε^2 * len2 p.d.b),
    overhead p + c.ops + t.ops + b.ops + y.ops + u.ops + 5*n + 2⟩

def advance (pack : Pack) (p : Early.Params n) (z : Draw p) : Prop := (check pack p z).val.1

def accept (pack : Pack) (p : Early.Params n) (z : Draw p) :=
  if (check pack p z).val.2.2 then some (check pack p z).val.2.1 else none

def rejected (pack : Pack) (p : Early.Params n) (z : Draw p) : Prop :=
  ¬ advance pack p z ∧ accept pack p z = none

theorem proceed (p : Early.Params n) (z : Draw p) (hz : advance pack p z) :
    Reached p.A (p.l+1) :=
  RobustPower.test_reached (f := RobustPower.scaled (scale n p.l)
    (Doubling.apply p.A (pack p z.1).val (scale n p.l) p.κ p.L)) (z:=z.2) p.reached hz

theorem sound (pack : Pack) (p : Early.Params n) (z : Draw p) (x : Vec n)
    (hx : accept pack p z = some x) : p.d.Correct x := by
  unfold accept at hx
  split at hx
  next h =>
    rw [← Option.some.inj hx]
    simpa only [check, mv_val,Input.Correct] using h
  next => contradiction

theorem conditional (p : Early.Params n) (w : FastEmbed.Ω n) (hw : Good p (pack p w).val) :
    (∑ z with rejected pack p (w,z), (draws (1000*p.L) n).mass z) ≤ allowance p.L := by
  let q := (pack p w).val
  let f := RobustPower.scaled (scale n p.l) (Doubling.apply p.A q (scale n p.l) p.κ p.L)
  by_cases hs : scale n p.l ≤ sv p.A (n-1)^2
  · have hx := hw.2 hs
    have hc (z : Fin (1000*p.L) → Fin n → Bool) : (check pack p (w,z)).val.2.2 := by
      simpa only [check, mv_val,Input.Correct] using hx
    rw [sum_eq_zero]
    · exact allowance_nn _
    intro z hz
    have hh := (mem_filter.mp hz).2.2
    simp only [accept,hc z,ite_true,reduceCtorEq] at hh
  · have hq : RobustPower.Accurate p.A (scale n p.l) p.L (fun v => (f v).val) :=
      RobustPower.scaled_accurate (f := Doubling.apply p.A q (scale n p.l) p.κ p.L) hw.1
    refine le_trans ?_ (RobustPower.test_failure p.positive p.d.norm (le_of_not_ge hs)
      p.hl (by unfold Early.Params.L budget; omega) p.dim hq)
    exact sum_le_sum_of_subset_of_nonneg
      (fun z hz => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.1⟩)
      (fun z _ _ => (draws (1000*p.L) n).nn z)

theorem rejected_mass (spec : Spec pack U q0 ω) (p : Early.Params n) :
    (law p).avg (fun z => Input.flag (rejected pack p z)) ≤ 2 * allowance p.L := by
  obtain ⟨bad,hb,hg⟩ := spec.correct p
  rw [two_mul]
  refine (FastEmbed.mass_branch (FastEmbed.law n p.k p.L) (draws (1000*p.L) n)
    (fun w => w ∈ bad) (rejected pack p) (allowance_nn p.L) ?_).trans (add_le_add ?_ le_rfl)
  · intro w hw
    rw [FastEmbed.mass_filter]
    exact conditional p w (hg w hw)
  · rw [FastEmbed.mass_filter]
    simpa using hb

theorem risk_bound (spec : Spec pack U q0 ω) (p : Early.Params n) :
    (law p).avg (fun z => Input.flag (rejected pack p z)) ≤
      Input.risk p.l - Input.risk (p.l+1) := by
  have hl : (p.l:ℝ)+2 ≤ p.L := by
    exact_mod_cast (show p.l+2 ≤ p.L by unfold Early.Params.L budget; omega)
  have hp : (1:ℝ) ≤ p.L := by exact_mod_cast p.hl
  have hv : (0:ℝ) < p.L := zero_lt_one.trans_le hp
  have hb : (2:ℝ) ≤ 100*p.L := by linarith
  refine (rejected_mass spec p).trans ((mul_le_mul_of_nonneg_right hb (allowance_nn _)).trans ?_)
  rw [Input.risk,Input.risk,Nat.cast_add,Nat.cast_one,add_assoc,
    show (1:ℝ)+1 = 2 by norm_num]
  rw [show 1/(100*((p.l:ℝ)+1))-1/(100*(p.l+2)) =
      1/(100*((p.l:ℝ)+1)*(p.l+2)) by field_simp; ring]
  unfold allowance
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ 100 * (p.L:ℝ) * (100 * p.L * p.L) := by gcongr; linarith
    _ = 10000 * (p.L:ℝ)^3 := by ring
    _ ≤ _ := by gcongr <;> norm_num

/-! ## The complete adaptive experiment on normalized inputs -/

def loop (pack : Pack) (d : Input n) (hs : d.κ ≤ d.k) (j : ℕ) (hj : Reached d.A j) :
    Metered n :=
  let p : Early.Params n := ⟨d,j,hj,hs⟩
  .draw (law p) (full p) (fun z => (check pack p z).ops) fun z =>
    if h : advance pack p z then loop pack d hs (j+1) (proceed p z h)
    else .stop (accept pack p z)
termination_by d.limit - j
decreasing_by have hi : j+1 ≤ d.limit := d.bounded (proceed p z h); omega

theorem safe (pack : Pack) (d : Input n) (hs : d.κ ≤ d.k) (j : ℕ) (hj : Reached d.A j) :
    (loop pack d hs j hj).erase.Safe d.Correct := by
  let p : Early.Params n := ⟨d,j,hj,hs⟩
  rw [loop, Metered.erase, Run.Safe]
  intro z
  split
  next h => exact safe pack d hs (j+1) (proceed p z h)
  next => exact sound pack p z
termination_by d.limit - j
decreasing_by have hi : j+1 ≤ d.limit := d.bounded (proceed (pack:=pack) p z (by assumption)); omega

theorem failure (spec : Spec pack U q0 ω) (d : Input n) (hs : d.κ ≤ d.k)
    (j : ℕ) (hj : Reached d.A j) :
    (loop pack d hs j hj).erase.mass (fun z => z = none) ≤ Input.risk j := by
  let p : Early.Params n := ⟨d,j,hj,hs⟩
  rw [loop, Metered.erase, Run.mass, Run.mean]
  calc
    _ ≤ (law p).avg (fun z => Input.flag (rejected pack p z) + Input.risk (j+1)) := by
      apply History.mono
      intro z
      split
      next h =>
        exact (failure spec d hs (j+1) (proceed p z h)).trans
          (le_add_of_nonneg_left (by unfold Input.flag; split <;> norm_num))
      next h =>
        change ¬advance pack p z at h
        rw [Metered.erase, Run.mean, rejected, and_iff_right h]
        exact le_add_of_nonneg_right (by unfold Input.risk; positivity)
    _ ≤ _ := by
      rw [History.add]
      exact (add_le_add (risk_bound spec p)
        ((law p).const (a:=Input.risk (j+1)) (by unfold Input.risk; positivity))).trans
        (by change Input.risk j - Input.risk (j+1) + Input.risk (j+1) ≤ Input.risk j; linarith)
termination_by d.limit - j
decreasing_by have hi : j+1 ≤ d.limit := d.bounded (proceed (pack:=pack) p z (by assumption)); omega

def solver (pack : Pack) (d : Input n) (hs : d.κ ≤ d.k) :=
  loop pack d hs 0 (reached_zero d.A)

theorem success (spec : Spec pack U q0 ω) (d : Input n) (hs : d.κ ≤ d.k) :
    (solver pack d hs).erase.Safe d.Correct ∧
    99/100 ≤ (solver pack d hs).erase.mass (fun z => ∃ x, z = some x ∧ d.Correct x) := by
  have h : (solver pack d hs).erase.Safe d.Correct := safe pack d hs 0 (reached_zero d.A)
  refine ⟨h, ?_⟩
  rw [Run.correct_mass h]
  have h₁ := failure spec d hs 0 (reached_zero d.A)
  have h₂ := (solver pack d hs).erase.complement (fun z => z = none)
  change (solver pack d hs).erase.mass _ ≤ Input.risk 0 at h₁
  norm_num [Input.risk] at h₁
  linarith only [h₁,h₂]

/-! ## Costs on arbitrary paths, with a single preprocessing charge -/

theorem overhead_bound (p : Early.Params n) :
    (overhead p:ℝ) ≤ 20000*(p.L:ℝ)*nnz p.A := by
  have h0 := (FastEmbed.setup_spec n p.k p.L).1
  have ho := FastEmbed.order_linear p.positive
  have h1 : 1 ≤ p.L := p.hl
  have h2 : 1 ≤ nnz p.A := p.positive.trans p.hN
  have h3 := p.hN
  have he : overhead p ≤ 20000*p.L*nnz p.A := by
    unfold overhead
    have h4 := Nat.mul_le_mul_left (2*p.L+1) ho
    have h5 := Nat.mul_le_mul_left p.L h3
    have h6 := Nat.le_mul_of_pos_left n h1
    have h7 := Nat.le_mul_of_pos_right p.L h2
    rw [add_mul,one_mul] at h4
    nlinarith only [h0,h1,h4,h5,h6,h7]
  exact_mod_cast he

def fund (d : Input n) (ω : ℝ) := (nnz d.A:ℝ)*d.κ+(d.k:ℝ)^ω
def reserve (p : Early.Params n) (U : ℝ) (q0 : ℕ) (ω : ℝ) :=
  10^8*(p.L:ℝ)*(U*(p.L:ℝ)^q0*fund p.d ω)

theorem fund_nn (d : Input n) (ω : ℝ) : 0 ≤ fund d ω := by
  have hn := zero_le_one.trans d.bound
  unfold fund
  positivity

theorem fund_sparse (d : Input n) (ω : ℝ) : (nnz d.A:ℝ) ≤ fund d ω :=
  (le_mul_of_one_le_right (by positivity) d.bound).trans
    (le_add_of_nonneg_right (by positivity))

theorem action_big (spec : Spec pack U q0 ω) (p : Early.Params n) :
    let X := U*(p.L:ℝ)^q0*nnz p.A
    (nnz p.A:ℝ) ≤ X ∧ (p.L:ℝ) ≤ X := by
  intro X
  have hl : (1:ℝ) ≤ p.L := by exact_mod_cast p.hl
  have hn : (1:ℝ) ≤ nnz p.A := by exact_mod_cast p.positive.trans p.hN
  have hu : 1 ≤ U := (by norm_num : (1:ℝ) ≤ 10^8).trans spec.hU
  have hc : (p.L:ℝ) ≤ (p.L:ℝ)^q0 := by
    simpa using pow_le_pow_right₀ hl ((by decide : 1 ≤ 2).trans spec.hq)
  have hh := hc.trans (le_mul_of_one_le_left (by positivity) hu)
  exact ⟨le_mul_of_one_le_left (by positivity) (hl.trans hh),
    hh.trans (le_mul_of_one_le_right (zero_le_one.trans (hl.trans hh)) hn)⟩

theorem reserve_big (spec : Spec pack U q0 ω) (p : Early.Params n) :
    (p.L:ℝ)*nnz p.A ≤ reserve p U q0 ω ∧
    U*(p.L:ℝ)^q0*fund p.d ω ≤ reserve p U q0 ω := by
  have hu := (by norm_num : (0:ℝ) ≤ 10^8).trans spec.hU
  have hl : (1:ℝ) ≤ p.L := by exact_mod_cast p.hl
  have hn := fund_nn p.d ω
  have hh := (action_big spec p).1.trans
    (mul_le_mul_of_nonneg_left (fund_sparse p.d ω) (by positivity : 0 ≤ U*(p.L:ℝ)^q0))
  unfold reserve
  exact ⟨mul_le_mul (le_mul_of_one_le_left (by positivity) (by norm_num)) hh
    (by positivity) (by positivity), le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le (by norm_num) hl)⟩

theorem apply_cost (spec : Spec pack U q0 ω) (p : Early.Params n)
    (w : FastEmbed.Ω n) (s : ℝ) (v : Vec n) :
    ((Doubling.apply p.A (pack p w).val s p.κ p.L v).ops:ℝ) ≤ reserve p U q0 ω := by
  let X := U*(p.L:ℝ)^q0*nnz p.A
  let i := Doubling.levels p.κ p.L
  have hq (x) : ((pack p w).val x).ops ≤ ⌊X⌋₊ := Nat.le_floor (spec.action p w x)
  have hg (x) : ((gram p.A s).eval x).ops ≤ 4*nnz p.A + 2*n := (gram_valid _ _).2 x
  have hb : (Doubling.apply p.A (pack p w).val s p.κ p.L v).ops ≤
      (2*2^i)*(4*nnz p.A + 2*n + ⌊X⌋₊ + 3*n + 3*i + 12) :=
    (Doubling.cost hq hg i v).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ 1))
  have hc : p.κ ≤ 2^p.L := p.small.trans (by exact_mod_cast p.d.hkn.le.trans p.dim)
  have hd : (i:ℝ) ≤ 4*p.L := by exact_mod_cast Doubling.levels_le p.d.bound p.hL hc
  obtain ⟨hN,hL⟩ := action_big spec p
  have hn : (n:ℝ) ≤ nnz p.A := by exact_mod_cast p.hN
  have hl : (1:ℝ) ≤ p.L := by exact_mod_cast p.hl
  have hx : 0 ≤ X := (zero_le_one.trans hl).trans hL
  have ht : 4*(nnz p.A:ℝ) + 2*n + ⌊X⌋₊ + 3*n + 3*i + 12 ≤ 40*X := by
    change (nnz p.A:ℝ) ≤ X at hN
    change (p.L:ℝ) ≤ X at hL
    linarith only [hN,hL,hn,hl,hd,Nat.floor_le hx]
  have hu := (by norm_num : (0:ℝ) ≤ 10^8).trans spec.hU
  have hk : 0 ≤ p.κ := zero_le_one.trans p.d.bound
  have hw : p.κ * X ≤ U*(p.L:ℝ)^q0*fund p.d ω := by
    unfold X
    rw [mul_comm p.κ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  have ht' := Nat.cast_le (α:=ℝ) |>.mpr hb
  push_cast at ht'
  refine ht'.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left (Doubling.levels_bound p.d.bound p.hL) (by norm_num : (0:ℝ) ≤ 2))
    ht (by positivity) (by positivity)).trans ?_)
  unfold reserve
  calc
    _ = 32768000 * (p.L:ℝ) * (p.κ * X) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
      hw (by positivity) (by positivity)

/-- Both the scaled power action and the physical solve are paid out of
the sparse reserve. The dense setup never occurs inside this bound. -/
theorem test_cost (spec : Spec pack U q0 ω) (p : Early.Params n)
    (w : FastEmbed.Ω n) (z : Fin (1000*p.L) → Fin n → Bool) :
    let s := scale n p.l
    let f := RobustPower.scaled s (Doubling.apply p.A (pack p w).val s p.κ p.L)
    ((RobustPower.test p.A f s p.L z).ops:ℝ) ≤
       30000 * (p.L:ℝ)^2 * reserve p U q0 ω := by
  intro s f
  let W := reserve p U q0 ω
  have hl : (1:ℝ) ≤ p.L := by exact_mod_cast p.hl
  have hn : (n:ℝ) ≤ nnz p.A := by exact_mod_cast p.hN
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast p.positive
  have hN : (nnz p.A:ℝ) ≤ W :=
    (le_mul_of_one_le_left (by positivity) hl).trans (reserve_big spec p).1
  have hw : 0 ≤ W := (zero_le_one.trans h1).trans (hn.trans hN)
  have hf (x) : (f x).ops ≤ ⌊2*W⌋₊ := by
    apply Nat.le_floor
    change (((Doubling.apply p.A (pack p w).val s p.κ p.L x).ops + n : ℕ):ℝ) ≤ _
    rw [Nat.cast_add,two_mul]
    exact add_le_add (apply_cost spec p w s x) (hn.trans hN)
  have hb := Nat.cast_le (α:=ℝ) |>.mpr (RobustPower.test_cost p.A hf s p.L z)
  push_cast at hb
  refine hb.trans ?_
  have he : 2*(nnz p.A:ℝ)+4*n+2 ≤ 10*(p.L:ℝ)*W := by
    linarith only [hn,h1,hN,le_mul_of_one_le_left hw hl]
  calc
    _ ≤ 1000*(p.L:ℝ)*(10*(p.L:ℝ)*(2*W) + 10*(p.L:ℝ)*W) := by
      gcongr
      exact Nat.floor_le (by positivity)
    _ = _ := by unfold W; ring

def fee (d : Input n) (U : ℝ) (q0 : ℕ) (ω : ℝ) :=
  10^13 * U * d.X^(q0+3) * fund d ω

theorem charge_bound (spec : Spec pack U q0 ω) (p : Early.Params n) (z : Draw p) :
    ((check pack p z).ops:ℝ) ≤ fee p.d U q0 ω := by
  let W := reserve p U q0 ω
  have hl : (1:ℝ) ≤ p.L := by exact_mod_cast p.hl
  have hn : (n:ℝ) ≤ nnz p.A := by exact_mod_cast p.hN
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast p.positive
  have hN : (nnz p.A:ℝ) ≤ W :=
    (le_mul_of_one_le_left (by positivity) hl).trans (reserve_big spec p).1
  have hw : 0 ≤ W := (zero_le_one.trans h1).trans (hn.trans hN)
  have ht := test_cost spec p z.1 z.2
  have ha := apply_cost spec p z.1 0 (p.Aᵀ *ᵥ p.d.b)
  have hu := (by norm_num : (0:ℝ) ≤ 10^8).trans spec.hU
  have hs : ((pack p z.1).ops:ℝ) ≤ W := by
    refine (spec.setup p z.1).trans (le_trans ?_ (reserve_big spec p).2)
    exact mul_le_mul_of_nonneg_left
      (add_le_add (le_mul_of_one_le_right (by positivity) p.d.bound) le_rfl) (by positivity)
  have ho : (overhead p:ℝ) ≤ 20000*W := by
    refine (overhead_bound p).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (reserve_big spec p).1 (by norm_num)
  refine le_trans (b := 100000*(p.L:ℝ)^2*W) ?_ ?_
  · simp only [check, mv_ops, nnz_trans, mv_val]
    push_cast
    dsimp only at ht
    unfold W at *
    linarith only [ho,hs,ht,ha,hn,h1,hN,le_mul_of_one_le_left hw (one_le_pow₀ hl (n:=2))]
  · have hm := fund_nn p.d ω
    calc
      _ = 10^13*U*(p.L:ℝ)^(q0+3)*fund p.d ω := by
        unfold W reserve
        rw [pow_add]
        ring
      _ ≤ _ := by
        unfold fee
        gcongr
        exact p.d.budget_le p.reached

theorem paths (spec : Spec pack U q0 ω) (d : Input n) (hs : d.κ ≤ d.k)
    (j : ℕ) (hj : Reached d.A j) :
    (loop pack d hs j hj).Within ((d.X-(j:ℝ))*fee d U q0 ω) := by
  let p : Early.Params n := ⟨d,j,hj,hs⟩
  let C := fee d U q0 ω
  have hc : 0 ≤ C := by
    have hU := (by norm_num : (0:ℝ) ≤ 10^8).trans spec.hU
    have hx := zero_le_one.trans d.X_one
    have hm := fund_nn d ω
    unfold C fee
    positivity
  have hstep : (j:ℝ)+1 ≤ d.X := by
    refine le_trans ?_ (d.budget_le hj)
    exact_mod_cast (show j+1 ≤ budget n j d.ε by unfold budget; omega)
  rw [loop,Metered.Within]
  intro z
  have ht : ((check pack p z).ops:ℝ) ≤ C := charge_bound spec p z
  have he : (d.X - ((j+1:ℕ):ℝ))*C ≤ (d.X-(j:ℝ))*C - (check pack p z).ops := by
    push_cast
    linarith only [ht]
  split
  next h => exact (paths spec d hs (j+1) (proceed p z h)).mono he
  next =>
    rw [Metered.Within]
    exact (mul_nonneg (sub_nonneg.mpr (by push_cast; exact hstep)) hc).trans he
termination_by d.limit - j
decreasing_by have hi : j+1 ≤ d.limit := d.bounded (proceed (pack:=pack) p z (by assumption)); omega

theorem solver_cost (spec : Spec pack U q0 ω) (d : Input n) (hs : d.κ ≤ d.k) :
    (solver pack d hs).Within (10^13*U*d.X^(q0+4)*fund d ω) := by
  have h := paths spec d hs 0 (reached_zero d.A)
  rw [Nat.cast_zero,sub_zero] at h
  refine h.mono (le_of_eq ?_)
  rw [fee, show q0+4=q0+3+1 by omega, pow_succ]
  ring

/-- No stopping time or unknown spectral ratio appears in the algorithm.
The prefix for a normalized solve pays a scan and rescaling of the sparse
matrix and right hand side. -/
def hybrid (pack : Pack) (b : Vec n) (hkn : k < n) (hA : IsUnit A.det)
    (hκ : 1 ≤ κ) (htail : sv A k ≤ κ*sv A (n-1)) (he : 0 < ε) (he' : ε < 1/2) :
    Metered n :=
  if h : (k:ℝ) ≤ κ then
    let y := Baseline.solve A b ε
    pay y.ops (.stop (some y.val))
  else
    let hk : 1 ≤ k := by exact_mod_cast hκ.trans (not_le.mp h).le
    let d := prepare b hk hkn hA hκ htail he he'
    pay (64*nnz A) (solver pack d (not_le.mp h).le)

def constant (U : ℝ) (q0 : ℕ) := 10^14 * U * 13^(q0+4)

theorem constant_pos (hU : 10^8 ≤ U) (q0 : ℕ) : 0 < constant U q0 := by
  have hu := (by norm_num : (0:ℝ) < 10^8).trans_le hU
  unfold constant
  positivity

private theorem envelope (spec : Spec pack U q0 ω) (k : ℕ)
    (hn : 0 < n) (hA : IsUnit A.det) (hκ : 1 ≤ κ) (he : 0 < ε) (he' : ε < 1/2) :
    let X := 13 * Schedule.logScale A ε
    let M := (nnz A:ℝ)*κ+(k:ℝ)^ω
    let T := constant U q0 * (Schedule.logScale A ε)^(q0+4) * M
    10^6*(1+Real.log (n/ε))*((nnz A:ℝ)*κ) ≤ T ∧
      64*(nnz A:ℝ) + 10^13*U*X^(q0+4)*M ≤ T := by
  intro X M T
  let Z := Schedule.logScale A ε
  have hu : 1 ≤ U := (by norm_num : (1:ℝ) ≤ 10^8).trans spec.hU
  have hκ' := zero_le_one.trans hκ
  have h0 : 0 ≤ M := by unfold M; positivity
  have h1 : 1 ≤ sv A 0 / sv A (n-1) :=
    (one_le_div (sv_pos hn hA)).mpr (sv_mono A (Nat.zero_le _))
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht : 1 ≤ (n:ℝ)/ε := (le_div_iff₀ he).mpr (by linarith)
  have hg : 1 + Real.log (n/ε) ≤ Z := by
    apply add_le_add le_rfl
    exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) h1) he.le)
  have hℓ := Real.log_nonneg ht
  have hz : 1 ≤ Z := (le_add_of_nonneg_right hℓ).trans hg
  have hz' : Z ≤ X := le_mul_of_one_le_left (zero_le_one.trans hz) (by norm_num)
  have hx := hz.trans hz'
  have hq : X ≤ X^(q0+4) := by
    simpa using pow_le_pow_right₀ hx (show 1 ≤ q0+4 by omega)
  have hp := hx.trans hq
  have hm : (nnz A:ℝ)*κ ≤ M := le_add_of_nonneg_right (by positivity)
  have hN : (nnz A:ℝ) ≤ M := (le_mul_of_one_le_right (by positivity) hκ).trans hm
  have hc : T = 10^14*U*X^(q0+4)*M := by
    unfold T constant X
    rw [mul_pow (13:ℝ)]
    ring
  rw [hc]
  constructor
  · exact mul_le_mul (mul_le_mul (by linarith : (10:ℝ)^6 ≤ 10^14*U)
      ((hg.trans hz').trans hq) (by linarith) (by positivity)) hm (by positivity) (by positivity)
  · have h2 := hN.trans (le_mul_of_one_le_left h0 (one_le_mul_of_one_le_of_one_le hu hp))
    have h3 := (zero_le_one.trans (one_le_mul_of_one_le_of_one_le hu hp))
    linarith only [h2,mul_nonneg h3 h0]

/-- The parametric outer theorem. Once the fixed packing implementation
satisfies Spec, this one algorithm handles arbitrary real sparse inputs
including k = 0. The work inequality holds even on zero-mass paths. -/
theorem sparse_packed (spec : Spec pack U q0 ω)
    (b : Vec n) (hkn : k < n) (hA : IsUnit A.det)
    (hκ : 1 ≤ κ) (htail : sv A k ≤ κ*sv A (n-1)) (he : 0 < ε) (he' : ε < 1/2) :
    let r := hybrid pack b hkn hA hκ htail he he'
    let P := fun x => len2 (A *ᵥ x - b) ≤ ε^2 * len2 b
    r.erase.Safe P ∧ 99/100 ≤ r.erase.mass (fun z => ∃ x, z = some x ∧ P x) ∧
      r.Within (constant U q0 * (Schedule.logScale A ε)^(q0+4) *
        ((nnz A:ℝ)*κ + (k:ℝ)^ω)) := by
  intro r P
  have hc := envelope spec k (by omega) hA hκ he he'
  unfold r hybrid
  split
  next h =>
    obtain ⟨ha,hb⟩ := Baseline.fallback hkn hA hκ h htail he he' b
    let y := Baseline.solve A b ε
    have hy : (Metered.stop (some y.val)).erase.Safe P := by
      intro x hx
      rw [← Option.some.inj hx]
      exact ha
    refine ⟨pay_safe _ hy,?_,?_⟩
    · rw [pay_mass,Run.correct_mass hy]
      norm_num [Metered.erase,Run.mass,Run.mean,Input.flag]
    have hh : (Metered.stop (some y.val)).Within 0 := le_rfl
    refine (pay_within y.ops hh).mono ?_
    rw [add_zero]
    exact hb.trans hc.1
  next h =>
    have hk : 1 ≤ k := by exact_mod_cast hκ.trans (not_le.mp h).le
    let d := prepare b hk hkn hA hκ htail he he'
    have hs : d.κ ≤ d.k := (not_le.mp h).le
    have hn := normalizer_spec hkn hA htail
    have heq : d.Correct = P := funext fun x => propext (scaled_residual A b x hn.1 ε)
    have hN : nnz d.A = nnz A := hn.2.2.2.1
    have hu : sv d.A 0 / sv d.A (n-1) = sv A 0 / sv A (n-1) := hn.2.2.2.2.2
    have hx : d.X = 13 * Schedule.logScale A ε := by
      rw [Input.X, Schedule.logScale, hu]
      rfl
    rw [← heq]
    have hh := success spec d hs
    refine ⟨pay_safe _ hh.1,?_,(pay_within _ (solver_cost spec d hs)).mono ?_⟩
    · rw [pay_mass]
      exact hh.2
    rw [fund,hx,hN,Nat.cast_mul,Nat.cast_ofNat]
    exact hc.2

def coordinateSolver (pack : Pack) (c : Coordinates n n) (b : Vec n)
    (hkn : k < n) (hA : IsUnit c.mat.det) (hκ : 1 ≤ κ)
    (ht : sv c.mat k / sv c.mat (n-1) ≤ κ) (he : 0 < ε) (he' : ε < 1/2) :
    Metered n :=
  hybrid pack b hkn hA hκ ((div_le_iff₀ (sv_pos (by omega) hA)).mp ht) he he'

/-- Sparse coordinates, the supplied ratio, and the ordinary Euclidean
residual. The work coefficient and exponent are independent of the input. -/
theorem coordinate_packed (spec : Spec pack U q0 ω) (c : Coordinates n n)
    (hc : ∀ i j h, c.value i j h ≠ 0) (b : Vec n)
    (hkn : k < n) (hA : IsUnit c.mat.det) (hκ : 1 ≤ κ)
    (ht : sv c.mat k / sv c.mat (n-1) ≤ κ) (he : 0 < ε) (he' : ε < 1/2) :
    let r := coordinateSolver pack c b hkn hA hκ ht he he'
    let P := fun x => norm₂ (c.mat *ᵥ x - b) ≤ ε * norm₂ b
    r.erase.Safe P ∧ 99/100 ≤ r.erase.mass (fun z => ∃ x, z = some x ∧ P x) ∧
      r.Within (constant U q0 *
        (1 + Real.log ((n:ℝ) * (sv c.mat 0 / sv c.mat (n-1)) / ε))^(q0+4) *
          ((c.entries:ℝ)*κ + (k:ℝ)^ω)) := by
  intro r P
  have hh : P = fun x => len2 (c.mat *ᵥ x - b) ≤ ε^2 * len2 b :=
    funext fun x => propext (residual_sq _ x b he).symm
  rw [hh,← c.count hc]
  exact sparse_packed spec b hkn hA hκ ((div_le_iff₀ (sv_pos (by omega) hA)).mp ht) he he'

#print axioms sparse_packed
#print axioms coordinate_packed
end KE01.TracePower.PackedOuter

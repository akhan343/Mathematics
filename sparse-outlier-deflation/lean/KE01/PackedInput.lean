import KE01.Radix

/-! # Building the packed approximate inverse on the rounded sparse input

Pack the two Walsh moments of the rounded integer matrix. Construct and
invert the small positive definite system at the supplied square
multiplication exponent. Store its quantized inverse once, then use the
normalized packed action on each operand. The relative error bound is
simultaneous for all operands and all sketches.
-/

noncomputable section
open Matrix Finset
namespace KE01.Radix
variable {n k r L j : ℕ} {u ω c : ℝ}

/-- The compressed inverse is charged separately by prepare_cost. -/
theorem action_precision {C : Mat n} {R : PowerApply.Pair n r}
    (hL : 1 ≤ L) (hn : n ≤ 2^L) (hr : r ≤ 2^(2*L))
    (hu : 0 < u) (hi : u⁻¹ ≤ bound (2*L)) (hv : R.Valid)
    (hc : ∀ i j, |C i j| ≤ 1) (hR : Entry R.mat (4*L)) (x : Vec n) :
    let F := PowerApply.filter C R.mat u L
    let D := (PowerApply.small C F u)⁻¹
    let P := PowerApply.preconditioner C F u
    let q := correction L (factor L C R u) (prepare L D).val u
    len2 ((q x).val - P⁻¹ *ᵥ x) ≤ (1/(2:ℝ)^(1000*L))^2 * len2 x := by
  intro F D P q
  have hd : Entry D (120*L^2) := by
    have h : Entry D (2*L) := fun i j => (small_entry C F hu i j).trans hi
    have hp : L ≤ L^2 := Nat.le_self_pow (by decide) _
    exact h.mono (by omega)
  rw [show P⁻¹ = _ from (PowerApply.woodbury C F hu).symm]
  exact correction_error hL hn hr hu hi (factor_spec L C hv u).1
    (Y_bound hL hn hu hi hc hR) hd x

#print axioms action_precision

/-- B and C. The halving loop and one rescaling per stored entry are
included in the integerize charge. Work on the existing support only. -/
def input (j : ℕ) (A : Mat n) : Work (Mat n × Mat n) :=
  let B := integerize j A
  let t := halving (j+2)
  let C := Matrix.of fun i l => if l ∈ colsOf A i then t.val*B.val i l else 0
  ⟨(B.val,C),B.ops⟩

theorem input_val (j : ℕ) (A : Mat n) :
    (input j A).val = ((integerize j A).val,rounded j A) := by
  refine Prod.ext rfl ?_
  ext i l
  by_cases h : A i l = 0
  · simp [input,colsOf,h,rounded,scaled,integerize_val,intMat,fixed_zero]
  · simp [input,colsOf,h,rounded,scaled,(halving_spec _).1]

theorem input_spec (j : ℕ) (A : Mat n) (ha : ∀ i l, |A i l| ≤ 1) :
    let Y := input j A
    let B := Y.val.1
    let C := Y.val.2
    C = scaled j B ∧ C = rounded j A ∧
    nnz B ≤ nnz A ∧ nnz C ≤ nnz B ∧
    (∀ i l, Fits (j+3) (B i l)) ∧
    (∀ i l, |C i l| ≤ 1 ∧ |C i l - A i l| ≤ ((2:ℝ)^(j+2))⁻¹) ∧
    (∀ x, len2 ((C - A) *ᵥ x) ≤ Power.scale n j / 16 * len2 x) ∧
    Y.ops ≤ nnz A * (scalarCost 0 (j+2)+2) + (j+2) := by
  dsimp only
  rw [input_val]
  exact ⟨rfl,rfl,integerize_nnz _ _,scaled_nnz _ _,integerize_fits _ _,
    rounded_entry _ ha,rounded_error _ ha,integerize_ops _ _⟩

def coefficient (ω c : ℝ) := (10:ℝ)^60 + Fast.setupCoeff ω c
def exponent (ω : ℝ) := 18 + 8*⌈ω⌉₊

theorem coefficient_lower (f : Fast ω c) : 10^8 ≤ coefficient ω c := by
  have := f.constant_nonneg
  unfold coefficient Fast.setupCoeff
  refine le_trans (by norm_num : (10:ℝ)^8 ≤ 10^60) ?_
  exact le_add_of_nonneg_right (by positivity)

/-- The only non-sparse matrix inverted here is the r-by-r SPD core.
The returned function reuses the prepared columns for every right hand side. -/
def build (f : Fast ω c) (A : Mat n) (k L j : ℕ) (u : ℝ) (w : FastEmbed.Ω n) :
    Work (Vec n → Work (Vec n)) :=
  let Y := input j A
  let R := PowerApply.sketch n k L w
  let H := core L j Y.val.1 R u
  let D := f.invert H.val
  let d := prepare L D.val
  let J := factor L Y.val.2 R u
  ⟨correction L J d.val u,Y.ops+H.ops+d.ops+D.ops⟩

/-- Correctness and positive definiteness of the matrix submitted to
fast inversion, independently of all embedding events. -/
theorem core_positive (A : Mat n) (k : ℕ) (w : FastEmbed.Ω n)
    (hL : 1 ≤ L) (hj : j ≤ L) (hn : n ≤ 2^L) (hu : 0 < u) :
    let B := (input j A).val.1
    let C := rounded j A
    let R := PowerApply.sketch n k L w
    let F := PowerApply.filter C R.mat u L
    let H := (core L j B R u).val
    H = PowerApply.small C F u ∧ H.PosDef := by
  intro B C R F H
  have he : H = PowerApply.small C F u :=
    (core_spec hL hj hn (integerize_fits j A) k w u).1
  exact ⟨he, he.symm ▸ PowerApply.small_pos C F hu⟩

theorem build_precision (f : Fast ω c) (A : Mat n) (k : ℕ) (w : FastEmbed.Ω n)
    (hL : 1 ≤ L) (hj : j ≤ L) (hn : n ≤ 2^L)
    (hu : 0 < u) (hi : u⁻¹ ≤ 2^(2*L)) (ha : ∀ i l, |A i l| ≤ 1) :
    let q := build f A k L j u w
    let C := rounded j A
    let F := PowerCore.filter C (FastEmbed.R n k L w)ᵀ u L
    let P := PowerCore.preconditioner C F u
    ∀ v, len2 ((q.val v).val - P⁻¹ *ᵥ v) ≤ (1/(2:ℝ)^(1000*L))^2 * len2 v := by
  intro q C F P v
  let R := PowerApply.sketch n k L w
  let H := (core L j (integerize j A).val R u).val
  have h : H = PowerApply.small C F u ∧ H.PosDef := core_positive A k w hL hj hn hu
  have hd : (f.invert H).val = (PowerApply.small C F u)⁻¹ := by
    rw [f.invert_val H h.2,h.1]
  have hr : FastEmbed.width n k L ≤ 2^(2*L) :=
    (min_le_left _ _).trans ((FastEmbed.order_bound hn).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have hc : ∀ i l, |C i l| ≤ 1 := fun i l => (rounded_entry j ha i l).1
  have hb : Entry R.mat (4*L) := fun i l => (Walsh.sketch_fit hn k w i l).2
  have hq : q.val = correction L (factor L C R u) (prepare L (f.invert H).val).val u := by
    dsimp only [q,build]
    rw [input_val]
  rw [hq,hd]
  exact action_precision hL hn hr hu hi (PowerApply.sketch_valid k hn w) hc hb v

private theorem setup_aux {N M d : ℕ} (hL : 1 ≤ L) (hj : j ≤ L) (hN : 1 ≤ N)
    (hM : M ≤ N) (hd : d ≤ 2*N) (hr : r ≤ 2*N) :
    N*(scalarCost 0 (j+2)+2)+(j+2) + coreBudget L j M ((L+1)*d) r +
      100000*L^2*(1+r*r) ≤ 10^8*L^2*(N+r^2) := by
  have hp : L ≤ L^2 := Nat.le_self_pow (by decide) _
  have h1 : L^2 ≤ L^2*N := Nat.le_mul_of_pos_right _ hN
  have h2 : N ≤ L^2*N := Nat.le_mul_of_pos_left _ (hL.trans hp)
  have h3 := Nat.mul_le_mul_right N hp
  have h4 := Nat.mul_le_mul_right N hj
  have h5 := Nat.mul_le_mul_left L hM
  have h6 := Nat.mul_le_mul_left L hd
  have h7 : r^2 ≤ L^2*r^2 := Nat.le_mul_of_pos_left _ (hL.trans hp)
  have h8 := Nat.zero_le (r^2)
  unfold scalarCost coreBudget collectBudget
  linarith

private theorem action_aux {N M d : ℕ} (hL : 1 ≤ L) (hn0 : 0 < n) (hN : n ≤ N)
    (hM : M ≤ N) (hd : d ≤ 2*N) (hr : r ≤ 2*N) :
    2*(2*M+(10*L*(4*M+n+2)+(L+1)*d)) + 100000*L^2*(1+r+r) + 7*n+3 ≤
      10^8*L^2*N := by
  have hp : L ≤ L^2 := Nat.le_self_pow (by decide) _
  have h1 : L^2 ≤ L^2*N := Nat.le_mul_of_pos_right _ (hn0.trans_le hN)
  have h2 : N ≤ L^2*N := Nat.le_mul_of_pos_left _ (hL.trans hp)
  have h3 := Nat.mul_le_mul_right N hp
  have h4 := Nat.mul_le_mul_left L hN
  have h5 := Nat.mul_le_mul_left L hM
  have h6 := Nat.mul_le_mul_left L hd
  have h7 := Nat.mul_le_mul_left (L^2) hr
  linarith

theorem build_setup (f : Fast ω c) (A : Mat n) (k : ℕ) (w : FastEmbed.Ω n) (u : ℝ)
    (hω : 2 < ω) (hL : 1 ≤ L) (hj : j ≤ L) (hn : n ≤ 2^L)
    (hn0 : 0 < n) (hN : n ≤ nnz A) :
    ((build f A k L j u w).ops:ℝ) ≤
      coefficient ω c * (L:ℝ)^exponent ω * ((nnz A:ℝ)+(k:ℝ)^ω) := by
  let Y := input j A
  let R := PowerApply.sketch n k L w
  let r := FastEmbed.width n k L
  let H := core L j Y.val.1 R u
  let Z := prepare L (f.invert H.val).val
  have h1 : 1 ≤ nnz A := hn0.trans_le hN
  have h1' : 1 ≤ (nnz A:ℝ) := by exact_mod_cast h1
  have hd := (FastEmbed.order_linear hn0).trans (Nat.mul_le_mul_left 2 hN)
  have hr : r ≤ 2*nnz A := (min_le_left _ _).trans hd
  have he : H.ops ≤ coreBudget L j (nnz (integerize j A).val)
      ((L+1)*FastEmbed.order n) r := (core_spec hL hj hn (integerize_fits j A) k w u).2
  have h0 : Y.ops+H.ops+Z.ops ≤ 10^8*L^2*(nnz A+r^2) :=
    (Nat.add_le_add (Nat.add_le_add (integerize_ops j A) he)
      (prepare_cost hL _)).trans (setup_aux hL hj h1 (integerize_nnz j A) hd hr)
  change ((Y.ops+H.ops+Z.ops+(f.invert H.val).ops:ℕ):ℝ) ≤ _
  rw [Nat.cast_add]
  have hwidth : r ≤ 10^20 * (k+1) * L^8 := min_le_right _ _
  exact f.packed_setup hω hL h1' hwidth (by exact_mod_cast h0) H.val

theorem build_action (f : Fast ω c) (A : Mat n) (k : ℕ) (w : FastEmbed.Ω n) (u : ℝ)
    (hL : 1 ≤ L) (j : ℕ) (hn : n ≤ 2^L) (hn0 : 0 < n) (hN : n ≤ nnz A) (x : Vec n) :
    (((build f A k L j u w).val x).ops:ℝ) ≤
      coefficient ω c * (L:ℝ)^exponent ω * (nnz A:ℝ) := by
  let C := (input j A).val.2
  let R := PowerApply.sketch n k L w
  let H := core L j (input j A).val.1 R u
  let d := (prepare L (f.invert H.val).val).val
  have hv := PowerApply.sketch_valid k hn w
  obtain ⟨hv',_,hc⟩ := factor_spec L C hv u
  have hd := (FastEmbed.order_linear hn0).trans (Nat.mul_le_mul_left 2 hN)
  have hr : FastEmbed.width n k L ≤ 2*nnz A := (min_le_left _ _).trans hd
  have hm : nnz C ≤ nnz A := by
    unfold C
    rw [input_val]
    exact (scaled_nnz _ _).trans (integerize_nnz _ _)
  have hc' := correction_cost hL hv' d u x
  rw [hc] at hc'
  have h : ((build f A k L j u w).val x).ops ≤ 10^8*L^2*nnz A :=
    hc'.trans (action_aux hL hn0 hN hm hd hr)
  refine (Nat.cast_le (α:=ℝ) |>.mpr h).trans ?_
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hu := coefficient_lower f
  have hv' : (L:ℝ)^2 ≤ (L:ℝ)^exponent ω := pow_le_pow_right₀ hl (by unfold exponent; omega)
  exact mul_le_mul_of_nonneg_right (mul_le_mul hu hv' (sq_nonneg _)
    ((by norm_num : (0:ℝ) ≤ 10^8).trans hu)) (Nat.cast_nonneg _)

/-- A deterministic precision and complexity statement, pathwise even
when the random embedding misses the high eigenspace. The map being
approximated is the exact inverse Q of the preconditioner P for that draw.
No assumption of linearity of the computed callback q.val is required. -/
theorem build_spec (f : Fast ω c) (A : Mat n) (k : ℕ) (w : FastEmbed.Ω n)
    (hω : 2 < ω) (hL : 1 ≤ L) (hj : j ≤ L) (hn : n ≤ 2^L)
    (hn0 : 0 < n) (hN : n ≤ nnz A) (hu : 0 < u)
    (hi : u⁻¹ ≤ 2^(2*L)) (ha : ∀ i l, |A i l| ≤ 1) :
    let q := build f A k L j u w
    let C := rounded j A
    let F := PowerCore.filter C (FastEmbed.R n k L w)ᵀ u L
    let P := PowerCore.preconditioner C F u
    (q.ops:ℝ) ≤ coefficient ω c * (L:ℝ)^exponent ω * ((nnz A:ℝ)+(k:ℝ)^ω) ∧
    (∀ x, ((q.val x).ops:ℝ) ≤ coefficient ω c * (L:ℝ)^exponent ω * (nnz A:ℝ)) ∧
    ∀ v, len2 ((q.val v).val - P⁻¹ *ᵥ v) ≤ (1/(2:ℝ)^(1000*L))^2 * len2 v :=
  ⟨build_setup f A k w u hω hL hj hn hn0 hN,
   build_action f A k w u hL j hn hn0 hN,
   build_precision f A k w hL hj hn hu hi ha⟩

#print axioms input_spec
#print axioms build_spec

end KE01.Radix

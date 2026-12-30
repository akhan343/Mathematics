import KE01.PowerApplyRefine
import KE01.PowerCoreFrame
import KE01.FastEmbed

/-! # A filtered terminal solver with an explicit Walsh sketch

The input is a compressed matrix C, its shift, the integer parameters
and a pair of masks. The high spectral frame and the uncompressed
matrices enter only in the proof of success. The solver has a worst-case
field-operation bound on every pair of masks. -/

noncomputable section
open Matrix Finset KE01.Recursive KE01.Switch KE01.Power KE01.TracePower
namespace KE01.PowerApply
open KE01.Stack (Rect History)
variable {m d k n L t : ℕ} {u : ℝ}

def sketch (m k L : ℕ) (w : FastEmbed.Ω m) : Pair m (FastEmbed.width m k L) :=
  ⟨(FastEmbed.R m k L w)ᵀ, FastEmbed.adj m k L w, FastEmbed.fwd m k L w,
   (L+1) * FastEmbed.order m⟩

theorem sketch_valid (k : ℕ) (hm : m ≤ 2^L) (w : FastEmbed.Ω m) :
    (sketch m k L w).Valid where
  fwd := FastEmbed.adj_val m k L w
  adj x := by simp only [sketch,transpose_transpose,FastEmbed.fwd_val]
  fwd_ops := FastEmbed.adj_cost hm w
  adj_ops := FastEmbed.fwd_cost hm w

/-- Setup given a draw of the finite sketch law. The charge is for
construction of the inverse code. Subsequent calls use the stored cost bound. -/
def boosted (C : Rect m d) (k L : ℕ) (u : ℝ) (w : FastEmbed.Ω m) : Work (Code d) :=
  refined C (sketch m k L w) u L

theorem boosted_work (C : Rect m d) (w : FastEmbed.Ω m)
    (hu : 0 < u) (hk : 1 ≤ k) (hm : m ≤ 2^L) (hL : 10 ≤ L) :
    let K := boosted C k L u w
    K.val.Valid ∧ K.val.cost ≤ factor L * (1+m+d+nnz C+k^2) ∧
      K.ops ≤ factor L * k * (1+m+d+nnz C+k^2) := by
  refine refined_budget C _ hu (sketch_valid k hm w) hk (by omega) (min_le_right _ _) ?_
  refine Nat.mul_le_mul_left (L+1) ?_
  by_cases h : 0 < m
  · exact (FastEmbed.order_linear h).trans (by omega)
  · simp [show m = 0 by omega,FastEmbed.order]

/-- Convert the finite exceptional set for one fixed frame into a
dominated sublaw. No division by the survival probability occurs. -/
theorem boosted_frame {C : Rect m d} {Q : Rect m t}
    (hu : 0 < u) (hm : m ≤ 2^L) (hL : 10 ≤ L)
    (hQ : Qᵀ * Q = 1) (hc : Commute (Q * Qᵀ) (C * Cᵀ))
    (hlow : ∀ x, Qᵀ *ᵥ x = 0 → len2 (Cᵀ *ᵥ x) ≤ 16*u*len2 x)
    (bad : Finset (FastEmbed.Ω m))
    (hbad : (∑ w ∈ bad, (FastEmbed.law m k L).mass w) ≤ allowance L)
    (hemb : ∀ w ∉ bad, ∀ x : Vec t, len2 x / 2 ≤
      len2 (FastEmbed.R m k L w *ᵥ (Q *ᵥ x))) :
    ∃ p : History (FastEmbed.Ω m), Dominated p (FastEmbed.law m k L) ∧
      1 - allowance L ≤ totalMass p ∧ ∀ w, 0 < p.mass w →
        Accurate (primal C u) (boosted C k L u w).val.mat (theta L) := by
  let q := FastEmbed.law m k L
  let p : History (FastEmbed.Ω m) := {
    mass := fun w => if w ∈ bad then 0 else q.mass w
    nn := fun w => by split <;> simp [q.nn w]
    total := by
      refine le_trans (sum_le_sum ?_) q.total
      intro w _
      split <;> simp [q.nn w] }
  have hdom : Dominated p q := by
    intro w
    simp only [p]
    split <;> simp [q.nn w]
  have hsum : totalMass p + ∑ w ∈ bad, q.mass w = 1 := by
    have he : ∑ w ∈ bad, q.mass w = ∑ w, if w ∈ bad then q.mass w else 0 := by
      rw [←sum_filter]
      simp
    rw [he]
    refine Eq.trans (b := totalMass q) ?_ (FastEmbed.total m k L)
    simp only [totalMass,Stack.History.avg,p,mul_one,←sum_add_distrib]
    exact sum_congr rfl fun w _ => by split <;> simp
  refine ⟨p,hdom,sub_le_iff_le_add.mpr
    (hsum.symm.le.trans (add_le_add le_rfl hbad)),?_⟩
  intro w hw
  have hw' : w ∉ bad := by
    intro h
    simp [p,h] at hw
  refine refined_accurate hu (by omega) (sketch_valid k hm w) hQ hc hlow ?_ ?_
  · simpa only [sketch,transpose_transpose] using hemb w hw'
  · intro y
    simp only [sketch,transpose_transpose]
    exact (FastEmbed.upper hm w y).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega)) (len2_nonneg y))

/-! ## Fair-bit realization of the sketch law

One fair bit is used per input sign, followed by independent words
for the rounded coordinates. Word lengths depend only on the three
integer parameters. The charge for sampling is separate from the
field cost of setup on a given pair of masks. -/

def wordLengths (m k L : ℕ) : Fin (FastEmbed.order m) → ℕ :=
  fun _ => depth L (FastEmbed.target k L / FastEmbed.order m)

abbrev Tape (m k L : ℕ) := Bits (FastEmbed.order m) × Words (wordLengths m k L)

def draw (w : Tape m k L) : FastEmbed.Ω m :=
  (w.1,mask (wordLengths m k L) w.2)

def tapeMass (w : Tape m k L) : ℝ :=
  (Stack.fair (FastEmbed.order m)).mass w.1 * wordMass (wordLengths m k L) w.2

def bitCount (m k L : ℕ) :=
  FastEmbed.order m + ∑ i, 2 * wordLengths m k L i

theorem draw_bits (m k L : ℕ) :
    bitCount m k L ≤ (2*m+1)*(2*L+1) := by
  have he : FastEmbed.order m ≤ 2*m + 1 := by
    by_cases h : 0 < m
    · exact (FastEmbed.order_linear h).trans (by omega)
    · simp [show m = 0 by omega,FastEmbed.order]
  have hj (i : Fin (FastEmbed.order m)) : wordLengths m k L i ≤ L := (depth_spec _ _).1
  calc
    _ ≤ FastEmbed.order m + ∑ _i : Fin (FastEmbed.order m), 2 * L :=
      Nat.add_le_add_left (sum_le_sum fun i _ => Nat.mul_le_mul_left 2 (hj i)) _
    _ = FastEmbed.order m * (2*L+1) := by simp [Nat.mul_add,add_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ he

theorem draw_law (k L : ℕ) (y : FastEmbed.Ω m) :
    (∑ w : Tape m k L with draw w = y, tapeMass w) = (FastEmbed.law m k L).mass y := by
  let j := wordLengths m k L
  rcases y with ⟨y,z⟩
  let r := FastEmbed.rates (FastEmbed.order m) k L
  have hr : ∀ i, r.p i = (1/4)^j i := fun i => FastEmbed.rate_pow _ _ _
  rw [FastEmbed.law,branch_mass,←word_law r j hr,sum_filter,Fintype.sum_prod_type]
  rw [sum_eq_single y]
  · simp only [draw,tapeMass,Prod.mk.injEq,true_and,sum_filter,Finset.mul_sum,mul_ite,mul_zero,j]
  · intro s _ hs
    simp [draw,hs]
  · simp

theorem draw_avg (k L : ℕ) (F : FastEmbed.Ω m → ℝ) :
    (∑ w : Tape m k L, tapeMass w * F (draw w)) = (FastEmbed.law m k L).avg F := by
  simp only [Stack.History.avg,←draw_law,sum_filter,Finset.sum_mul,ite_mul,zero_mul]
  rw [←sum_comm (s := univ) (t := univ) (f := fun w y =>
    if draw w = y then tapeMass (m := m) (k := k) (L := L) w * F y else 0)]
  simp

theorem tape_total (m k L : ℕ) : (∑ w : Tape m k L, tapeMass w) = 1 := by
  simpa only [mul_one] using (draw_avg k L (fun _ : FastEmbed.Ω m => (1:ℝ))).trans
    (FastEmbed.total m k L)

variable {A : Mat n} {B : Rect m n} {C : Rect m d}

/-- A single terminal construction and all its later applications. The
bound on the number of operations applies to every draw. The statement
about the relative inverse error is simultaneous for every input vector
on the surviving law. -/
theorem boosted_spec (hu : 0 < u) (hk : 1 ≤ k) (hm : m ≤ 2^L) (hL : 10 ≤ L)
    (hs : sv A k ^ 2 ≤ u) (hrow : Stack.Approx A B u) (hcol : Stack.Approx Bᵀ Cᵀ u) :
    (∀ w, let K := boosted C k L u w
          K.val.Valid ∧ K.val.cost ≤ factor L * (1+m+d+nnz C+k^2) ∧
            K.ops ≤ factor L * k * (1+m+d+nnz C+k^2)) ∧
    ∃ p : History (FastEmbed.Ω m), Dominated p (FastEmbed.law m k L) ∧
      1 - allowance L ≤ totalMass p ∧ ∀ w, 0 < p.mass w →
        Accurate (primal C u) (boosted C k L u w).val.mat (theta L) := by
  obtain ⟨t,Q,htk,htm,hQ,hc,hlow⟩ := PowerCore.frame hu hs hrow hcol
  obtain ⟨bad,hbad,hemb⟩ := FastEmbed.lower Q hQ htk htm hm hL
  exact ⟨fun w => boosted_work C w hu hk hm hL,
    boosted_frame hu hm hL hQ hc hlow bad hbad hemb⟩

theorem boosted_success (hu : 0 < u) (hk : 1 ≤ k) (hm : m ≤ 2^L) (hL : 10 ≤ L)
    (hs : sv A k ^ 2 ≤ u) (hrow : Stack.Approx A B u) (hcol : Stack.Approx Bᵀ Cᵀ u) :
    ∃ p : History (FastEmbed.Ω m), Dominated p (FastEmbed.law m k L) ∧
      1 - allowance L ≤ totalMass p ∧ ∀ w, 0 < p.mass w →
        Accurate (primal C u) (boosted C k L u w).val.mat (theta L) :=
  (boosted_spec hu hk hm hL hs hrow hcol).2

/-- The same lower bound under the independent fair-bit implementation. -/
theorem tape_success (hu : 0 < u) (hk : 1 ≤ k) (hm : m ≤ 2^L) (hL : 10 ≤ L)
    (hs : sv A k ^ 2 ≤ u) (hrow : Stack.Approx A B u) (hcol : Stack.Approx Bᵀ Cᵀ u) :
    ∃ good : Finset (Tape m k L), 1 - allowance L ≤ ∑ x ∈ good, tapeMass x ∧
      ∀ x ∈ good, Accurate (primal C u) (boosted C k L u (draw x)).val.mat (theta L) := by
  obtain ⟨p,hp,hmass,ha⟩ := boosted_success hu hk hm hL hs hrow hcol
  refine ⟨univ.filter (fun x => 0 < p.mass (draw x)),?_,
    fun x hx => ha _ (mem_filter.mp hx).2⟩
  have he := draw_avg k L (fun w => if 0 < p.mass w then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,←sum_filter] at he
  rw [he]
  refine hmass.trans ?_
  simp only [totalMass,Stack.History.avg,mul_one]
  refine sum_le_sum fun w _ => ?_
  split
  · exact (hp w).trans_eq (mul_one _).symm
  next hn => rw [mul_zero]; exact le_of_not_gt hn

end KE01.PowerApply

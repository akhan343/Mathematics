module
public import SP03.JetExpHigh

/-! A sharper Taylor bound uses a lower bound for the first derivative,
which can be substantially higher than the bound for the input. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open DiagonalLoss HahnSeries
set_option maxHeartbeats 2000000

variable {a p q : ℚ} {x : F} {m : ℕ} {U V X : Mat m F}
variable (ha : 0 < a) (D : Derivation ℚ F F) (hd : High a D)

theorem expHigh_adjust (k : Lower p (D x)) :
    Lower (p+a) (expHigh ha D hd x - x - D x) := by
  intro g w
  have v : {n | (highFamily ha D hd x n).coeff g ≠ 0} ⊆
      (Finset.range 2 : Set ℕ) := by
    intro n b
    apply Finset.mem_range.mpr
    cases n with
    | zero => decide
    | succ n =>
      by_contra e
      have z : (1:ℚ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have r : g < p+n*a := by
        have j := mul_le_mul_of_nonneg_right z ha.le
        linarith
      have j := iterate_lower D hd k n g r
      have c : ((n+1).factorial:F)⁻¹ = single (0:ℚ) (((n+1).factorial:ℂ)⁻¹) := by
        change _ = (C : ℂ →+* F) _
        rw [map_inv₀,map_natCast]
      apply b
      change (term D x (n+1)).coeff g=0
      rw [term,Function.iterate_succ_apply,div_eq_mul_inv,c,coeff_mul_single,sub_zero,j,zero_mul]
  have h : (expHigh ha D hd x).coeff g = x.coeff g + (D x).coeff g := by
    change (highFamily ha D hd x).hsum.coeff g = _
    rw [SummableFamily.coeff_hsum_eq_sum_of_subset v]
    change (∑ i ∈ Finset.range 2, (term D x i).coeff g) = _
    simp [Finset.sum_range_succ,term]
  rw [coeff_sub,coeff_sub,h,add_sub_cancel_left,sub_self]

theorem expHigh_adjust_matrix (k : low p (md D U)) :
    low (p+a) ((expHigh ha D hd).mapMatrix U - U - md D U) :=
  fun i j => expHigh_adjust ha D hd (x:=U i j) (k i j)

theorem expHigh_lower_matrix (h : low q X) :
    low (q+a) ((expHigh ha D hd).mapMatrix X - X) :=
  fun i j => expHigh_lower ha D hd (x:=X i j) (h i j)

include ha hd in
theorem expHigh_step (c : critical U X) (h : low q X) (u : low p (V-U))
    (k : low (p+a) (V-U-md D U)) :
    ∃ U' X' : Mat m F, critical U' X' ∧ low (p+a) (V-U') ∧ low (q+a) (X'-X) := by
  have v : low p (md D U) := by
    convert u.sub (k.mono (by linarith : p ≤ p+a)) using 1
    abel
  refine ⟨_,_,expHigh_critical ha D hd c,?_,expHigh_lower_matrix ha D hd h⟩
  convert k.sub (expHigh_adjust_matrix ha D hd v) using 1
  abel

#print axioms expHigh_step
end SP03.Series.Jet


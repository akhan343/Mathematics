module
public import SP03.JetExp

/-! Exponentiation of any derivation raising Hahn orders by a positive amount.
The support argument uses only the order bound on the iterates. In particular
the action on coefficients need not consist of a single homogeneous shift. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open DiagonalLoss HahnSeries
set_option maxHeartbeats 2000000
variable {a p q : ℚ} {x : F}

def High (a : ℚ) (D : Derivation ℚ F F) :=
  ∀ {p : ℚ} {x : F}, Lower p x → Lower (p+a) (D x)

variable (ha : 0 < a) (D : Derivation ℚ F F) (hd : High a D)

include hd in
theorem iterate_lower (h : Lower p x) (n : ℕ) :
    Lower (p+n*a) (D^[n] x) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply',Nat.cast_succ,add_mul,one_mul,← add_assoc]
    exact hd ih

include hd in
theorem term_lower (h : Lower p x) (n : ℕ) :
    Lower (p+n*a) (term D x n) := by
  intro g k
  have v : (n.factorial:F)⁻¹ = single (0:ℚ) ((n.factorial:ℂ)⁻¹) := by
    change _ = (C : ℂ →+* F) _
    rw [map_inv₀,map_natCast]
  rw [term,div_eq_mul_inv,v,coeff_mul_single,sub_zero,iterate_lower D hd h n g k,zero_mul]

theorem finite_pwo (f : ℕ → F) (N : ℕ) :
    (⋃ n < N, (f n).support).IsPWO := by
  induction N with
  | zero => simp
  | succ N ih =>
    apply (ih.union (f N).isPWO_support).mono
    intro g h
    obtain ⟨n,b,u⟩ := Set.mem_iUnion₂.mp h
    rcases Nat.lt_succ_iff.mp b |>.eq_or_lt with rfl|e
    · exact Or.inr u
    exact Or.inl (Set.mem_iUnion₂.mpr ⟨_,e,u⟩)

include ha hd in
theorem cutoff (x : F) (g : ℚ) :
    ∃ N : ℕ, ∀ r ≤ g, ∀ n, (term D x n).coeff r ≠ 0 → n < N := by
  obtain ⟨N,h⟩ := exists_nat_gt ((g-x.order)/a)
  refine ⟨N,fun r k n b => ?_⟩
  by_contra e
  have t : (N:ℚ) ≤ n := Nat.cast_le.mpr (le_of_not_gt e)
  have v := (div_lt_iff₀ ha).mp (h.trans_le t)
  have l : Lower x.order x := fun _ w => coeff_eq_zero_of_lt_order w
  exact b (term_lower D hd l n r (by linarith))

include ha hd in
theorem high_pwo (x : F) : Set.IsPWO (⋃ n : ℕ, (term D x n).support) := by
  rw [Set.isPWO_iff_isWF,Set.isWF_iff_no_descending_seq]
  intro g down sub
  obtain ⟨N,b⟩ := cutoff ha D hd x (g 0)
  apply Set.isWF_iff_no_descending_seq.mp (finite_pwo (term D x) N).isWF g down
  intro m
  obtain ⟨n,h⟩ := Set.mem_iUnion.mp (sub m)
  refine Set.mem_iUnion₂.mpr ⟨n,?_,h⟩
  rw [mem_support] at h
  exact b _ (down.antitone (Nat.zero_le m)) n h

def highFamily (x : F) : SummableFamily ℚ ℂ ℕ where
  toFun := term D x
  isPWO_iUnion_support' := high_pwo ha D hd x
  finite_co_support' g := by
    obtain ⟨N,b⟩ := cutoff ha D hd x g
    exact (Set.finite_lt_nat N).subset (fun n h => b _ le_rfl n h)

theorem high_fixed (h : D x = 0) : (highFamily ha D hd x).hsum=x := by
  ext g
  have k : {n | (highFamily ha D hd x n).coeff g ≠ 0} ⊆ (({0} : Finset ℕ) : Set ℕ) := by
    intro n b
    cases n with
    | zero => simp
    | succ n =>
      exfalso
      apply b
      change (term D x (n+1)).coeff g = 0
      rw [term,Function.iterate_succ_apply,h,Function.iterate_fixed (map_zero _) n,zero_div,coeff_zero]
  rw [SummableFamily.coeff_hsum_eq_sum_of_subset k,Finset.sum_singleton]
  change (term D x 0).coeff g = x.coeff g
  simp [term]

def expHigh : F →+* F where
  toFun x := (highFamily ha D hd x).hsum
  map_zero' := high_fixed ha D hd (map_zero _)
  map_one' := high_fixed ha D hd (Derivation.map_one_eq_zero _)
  map_add' x y := by
    have e : highFamily ha D hd (x+y) = highFamily ha D hd x + highFamily ha D hd y :=
      SummableFamily.ext fun n => term_add _ _ _ n
    rw [e,SummableFamily.hsum_add]
  map_mul' x y := cauchy_sum _ _ _ (term_mul _ _ _)

theorem expHigh_partial (h : Lower p x) (N : ℕ) {g : ℚ} (w : g < p + N*a) :
    (expHigh ha D hd x).coeff g =
      ∑ n ∈ Finset.range N, (term D x n).coeff g := by
  change (highFamily ha D hd x).hsum.coeff g = _
  apply SummableFamily.coeff_hsum_eq_sum_of_subset (s:=highFamily ha D hd x)
  intro n b
  apply Finset.mem_range.mpr
  by_contra e
  have k := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℚ) |>.mpr (le_of_not_gt e)) ha.le
  exact b (term_lower D hd h n g (by linarith))

theorem expHigh_lower (h : Lower p x) :
    Lower (p+a) (expHigh ha D hd x - x) := by
  intro g t
  rw [coeff_sub,expHigh_partial ha D hd h 1 (by simpa using t)]
  simp [term]

theorem expHigh_second (h : Lower p x) :
    Lower (p+2*a) (expHigh ha D hd x - x - D x) := by
  intro g t
  rw [coeff_sub,coeff_sub,expHigh_partial ha D hd h 2 (by simpa using t)]
  simp [Finset.sum_range_succ,term]

theorem expHigh_critical {m : ℕ} {U X : Mat m F} (h : critical U X) :
    critical ((expHigh ha D hd).mapMatrix U) ((expHigh ha D hd).mapMatrix X) :=
  (Series.critical_embedding _ _ _).mp h

#print axioms expHigh_critical
#print axioms expHigh_lower
#print axioms expHigh_second
end SP03.Series.Jet


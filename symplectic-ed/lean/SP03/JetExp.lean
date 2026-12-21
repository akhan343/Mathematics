module
public import SP03.FlowRayRequired
/-! Exponentiation of the coefficient derivation with a positive Hahn shift. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open DiagonalLoss HahnSeries
set_option maxHeartbeats 2000000
variable {a q : ℚ}
open scoped Pointwise

/-- The repeated product rule in the form required by the Cauchy product. -/
theorem iterate_mul (D : Derivation ℚ F F) (n : ℕ) (x y : F) :
    D^[n] (x*y) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      n.choose ij.1 • (D^[ij.1] x * D^[ij.2] y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul (fun i j => D^[i] x * D^[j] y) n]
    simp only [Function.iterate_succ_apply',ih,map_sum,map_nsmul,Derivation.leibniz,
      smul_eq_mul,smul_add,Finset.sum_add_distrib,add_right_inj]
    refine Finset.sum_congr rfl fun ⟨i,j⟩ hij => ?_
    rw [Nat.choose_symm_of_eq_add (Finset.HasAntidiagonal.mem_antidiagonal.mp hij).symm,mul_comm]

def term (D : Derivation ℚ F F) (x : F) (n : ℕ) : F := D^[n] x / n.factorial

theorem term_mul (D : Derivation ℚ F F) (x y : F) (n : ℕ) :
    term D (x*y) n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, term D x ij.1 * term D y ij.2 := by
  rw [term,iterate_mul,Finset.sum_div]
  refine Finset.sum_congr rfl fun ⟨i,j⟩ h => ?_
  have e : i+j=n := Finset.HasAntidiagonal.mem_antidiagonal.mp h
  have k : (n.choose i:F) * i.factorial * j.factorial = n.factorial := by
    norm_cast
    rw [Nat.choose_symm_of_eq_add e.symm,← e]
    exact Nat.add_choose_mul_factorial_mul_factorial _ _
  have z (l : ℕ) : (l.factorial:F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [term,nsmul_eq_mul]
  field_simp [z i,z j,z n]
  rw [← k]
  ring

variable (a) (δ : Derivation ℚ ℂ ℂ)
def shifted : Derivation ℚ F F := (single a (1:ℂ)) • differentiate 0 δ

theorem coeff_shifted (x : F) (g : ℚ) :
    (shifted a δ x).coeff g = δ (x.coeff (g-a)) := by
  change (single a (1:ℂ) * differentiate 0 δ x).coeff g = _
  rw [coeff_single_mul,coeff_diff,zero_mul,zero_mul,zero_add,one_mul]

theorem coeff_iterate (x : F) (n : ℕ) (g : ℚ) :
    ((shifted a δ)^[n] x).coeff g = δ^[n] (x.coeff (g-n*a)) := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',coeff_shifted,ih,Function.iterate_succ_apply',
      Nat.cast_succ,show g-a-n*a=g-((n:ℚ)+1)*a by ring]

theorem coeff_term (x : F) (n : ℕ) (g : ℚ) :
    (term (shifted a δ) x n).coeff g = δ^[n] (x.coeff (g-n*a)) / n.factorial := by
  have k : (n.factorial:F)⁻¹ = single (0:ℚ) ((n.factorial:ℂ)⁻¹) := by
    change _ = (C : ℂ →+* F) _
    rw [map_inv₀,map_natCast]
  rw [term,div_eq_mul_inv,k,coeff_mul_single,sub_zero,coeff_iterate,div_eq_mul_inv]

theorem term_vanish (x : F) (n : ℕ) (g : ℚ) (h : x.coeff (g-n*a)=0) :
    (term (shifted a δ) x n).coeff g=0 := by
  rw [coeff_term,h,Function.iterate_fixed (map_zero δ) n,zero_div]

variable {a} (ha : 0 < a)
include ha in
theorem support_pwo (x : F) :
    Set.IsPWO (⋃ n : ℕ, (term (shifted a δ) x n).support) := by
  have t : Monotone (fun n : ℕ => (n:ℚ)*a) := by
    intro i j v; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr v) ha.le
  have p : Set.IsPWO (Set.univ : Set ℕ) := Set.isPWO_univ_iff.mpr inferInstance
  apply (x.isPWO_support.add (p.image_of_monotone t)).mono
  intro g h
  obtain ⟨n,b⟩ := Set.mem_iUnion.mp h
  refine ⟨g-n*a,?_,(n:ℚ)*a,⟨n,Set.mem_univ _,rfl⟩,sub_add_cancel _ _⟩
  rw [mem_support]
  rw [mem_support] at b
  exact fun e => b (term_vanish a δ x n g e)

include ha in
theorem finite_support (x : F) (g : ℚ) :
    {n : ℕ | (term (shifted a δ) x n).coeff g ≠ 0}.Finite := by
  obtain ⟨N,h⟩ := exists_nat_gt ((g-x.order)/a)
  apply (Set.finite_lt_nat N).subset
  intro n b
  by_contra e
  have t : (N:ℚ) ≤ n := Nat.cast_le.mpr (le_of_not_gt e)
  have v := (div_lt_iff₀ ha).mp (h.trans_le t)
  exact b (term_vanish a δ x n g (coeff_eq_zero_of_lt_order (by linarith)))

def family (ha : 0 < a) (δ : Derivation ℚ ℂ ℂ) (x : F) : SummableFamily ℚ ℂ ℕ :=
  ⟨term (shifted a δ) x,support_pwo δ ha x,finite_support δ ha x⟩


theorem term_add (D : Derivation ℚ F F) (x y : F) (n : ℕ) :
    term D (x+y) n = term D x n + term D y n := by
  have e : D^[n] (x+y) = D^[n] x + D^[n] y := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]
  rw [term,term,term,e,add_div]

theorem family_add (x y : F) :
    family ha δ (x+y) = family ha δ x + family ha δ y :=
  SummableFamily.ext fun n => term_add _ _ _ n

/-- Regroup the finitely supported coefficient at each exponent. A single
product series can have zero total on a degree even if its summands do not. -/
theorem cauchy_sum (s t : SummableFamily ℚ ℂ ℕ) (w : SummableFamily ℚ ℂ ℕ)
    (k : ∀ n, w n = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, s ij.1 * t ij.2) :
    w.hsum = s.hsum * t.hsum := by
  classical
  rw [← SummableFamily.hsum_mul]
  ext g
  let p := s.mul t
  let slots := (w.coeff g).support ∪ ((p.coeff g).support.image fun ij => ij.1+ij.2)
  let A := fun n : ℕ => Finset.HasAntidiagonal.antidiagonal n
  have v : {n | (w n).coeff g ≠ 0} ⊆ (slots : Set ℕ) := by
    intro n h
    exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h)
  have u : {ij | (p ij).coeff g ≠ 0} ⊆ (slots.biUnion A : Set (ℕ × ℕ)) := by
    intro ij h
    refine Finset.mem_biUnion.mpr ⟨ij.1+ij.2,Finset.mem_union_right _ ?_,?_⟩
    · exact Finset.mem_image.mpr ⟨ij,Finsupp.mem_support_iff.mpr h,rfl⟩
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  have d : (slots : Set ℕ).PairwiseDisjoint A := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro l b c
    exact ne ((Finset.HasAntidiagonal.mem_antidiagonal.mp b).symm.trans
      (Finset.HasAntidiagonal.mem_antidiagonal.mp c))
  rw [SummableFamily.coeff_hsum_eq_sum_of_subset v,
    SummableFamily.coeff_hsum_eq_sum_of_subset u,Finset.sum_biUnion d]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [k,coeff_sum]
  rfl

theorem family_mul (x y : F) :
    (family ha δ (x*y)).hsum = (family ha δ x).hsum * (family ha δ y).hsum :=
  cauchy_sum _ _ _ (term_mul _ _ _)

theorem hsum_fixed {x : F} (z : shifted a δ x = 0) : (family ha δ x).hsum=x := by
  ext g
  have h : {n | (family ha δ x n).coeff g ≠ 0} ⊆ (({0} : Finset ℕ) : Set ℕ) := by
    intro n b
    cases n with
    | zero => simp
    | succ n =>
      exfalso
      apply b
      change (term (shifted a δ) x (n+1)).coeff g = 0
      rw [term,Function.iterate_succ_apply,z,Function.iterate_fixed (map_zero _) n,zero_div,coeff_zero]
  rw [SummableFamily.coeff_hsum_eq_sum_of_subset h,Finset.sum_singleton]
  change (term (shifted a δ) x 0).coeff g = x.coeff g
  simp [term]

def exp (ha : 0 < a) (δ : Derivation ℚ ℂ ℂ) : F →+* F where
  toFun x := (family ha δ x).hsum
  map_zero' := hsum_fixed δ ha (map_zero _)
  map_one' := hsum_fixed δ ha (Derivation.map_one_eq_zero _)
  map_add' x y := by rw [family_add,SummableFamily.hsum_add]
  map_mul' := family_mul δ ha


variable {x : F}

/-- Every coefficient is an explicitly finite Taylor polynomial. -/
theorem exp_partial (ha : 0 < a) (δ : Derivation ℚ ℂ ℂ) (h : Lower q x)
    (N : ℕ) {g : ℚ} (w : g < q + N*a) :
    (exp ha δ x).coeff g =
      ∑ n ∈ Finset.range N, δ^[n] (x.coeff (g-n*a)) / n.factorial := by
  change (family ha δ x).hsum.coeff g = _
  have v : {n | (family ha δ x n).coeff g ≠ 0} ⊆ (Finset.range N : Set ℕ) := by
    intro n b
    apply Finset.mem_range.mpr
    by_contra e
    have k := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α:=ℚ) |>.mpr (le_of_not_gt e)) ha.le
    exact b (term_vanish a δ x n g (h _ (by linarith)))
  rw [SummableFamily.coeff_hsum_eq_sum_of_subset v]
  exact Finset.sum_congr rfl fun i _ => coeff_term a δ x i g

theorem exp_lower (ha : 0 < a) (δ : Derivation ℚ ℂ ℂ) (h : Lower q x) :
    Lower (q+a) (exp ha δ x - x) := by
  intro g t
  rw [coeff_sub,exp_partial ha δ h 1 (by simpa using t)]
  simp

theorem exp_coeff (ha : 0 < a) (δ : Derivation ℚ ℂ ℂ) (h : Lower q x) :
    (exp ha δ x - x).coeff (q+a) = δ (x.coeff q) := by
  rw [coeff_sub,exp_partial ha δ h 2 (by push_cast; linarith)]
  simp [Finset.sum_range_succ]

theorem exp_single (ha : 0 < a) (δ : Derivation ℚ ℂ ℂ) (q : ℚ) {c : ℂ} (h : δ c=0) :
    exp ha δ (single q c) = single q c := by
  apply hsum_fixed δ ha
  ext g
  rw [coeff_shifted,coeff_single,coeff_zero]
  split <;> simp [h]

theorem exp_critical (ha : 0 < a) (δ : Derivation ℚ ℂ ℂ) {m : ℕ} {U X : Mat m F}
    (h : critical U X) :
    critical ((exp ha δ).mapMatrix U) ((exp ha δ).mapMatrix X) :=
  (Series.critical_embedding _ _ _).mp h

#print axioms exp_critical
#print axioms exp_lower
#print axioms exp_coeff
#print axioms exp_single
end SP03.Series.Jet


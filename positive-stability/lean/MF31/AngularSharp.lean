module

public import MF31.RootCount

/-!
# Sharpness of the two-thirds count for the coefficient tests

Use m copies of a real matrix with the two primitive cube roots of unity
as eigenvalues, and m+1 copies of a positive scalar r. In the expansion
at r = 1 the coefficients of degrees congruent to 2 mod 3 first appear
at second order. The argument works simultaneously for r and r².
-/

@[expose] public section
namespace MF31.Angular
open Polynomial Filter Topology
noncomputable section
namespace Sharp

def quad : ℝ[X] := X^2-X+1

def poly (m : ℕ) (r : ℝ) := quad^m*(X+C r)^(m+1)

private def weight (m j k : ℕ) :=
  (quad^(m+1)*(X+1)^(m+2-j) * ((m+2).choose j : ℝ[X])).coeff k

private theorem coeff_expansion (m k : ℕ) (r : ℝ) :
    (poly (m+1) r).coeff k =
      ∑ j ∈ Finset.range (m+3), (r-1)^j * weight m j k := by
  rw [poly, show X+C r = C (r-1)+(X+1) by rw [map_sub,map_one]; ring_nf,
    add_pow,Finset.mul_sum, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  unfold weight
  rw [← C_pow, ← coeff_C_mul]
  congr 1
  ring_nf

private theorem coeff_base (m k : ℕ) :
    ((X^3+1:ℝ[X])^m).coeff k =
      if 3 ∣ k then (m.choose (k/3) : ℝ) else 0 := by
  have h := coeff_expand (p:=3) (by norm_num) ((X+1:ℝ[X])^m) k
  simpa [coeff_X_add_one_pow] using h

private theorem first (m k : ℕ) :
    weight m 0 k = (((X^3+1)^(m+1):ℝ[X])*(X+1)).coeff k ∧
    0 ≤ weight m 1 k := by
  have he : quad*(X+1) = X^3 + 1 := by unfold quad; ring
  constructor
  · unfold weight
    rw [Nat.choose_zero_right,Nat.cast_one,mul_one,Nat.sub_zero, pow_succ (X+1:ℝ[X]) (m+1),
      ← mul_assoc, ←mul_pow, he]
  unfold weight
  rw [show m+2-1=m+1 by omega, ←mul_pow, he, ← map_natCast C, coeff_mul_C, coeff_base]
  split <;> positivity

private theorem not_mod2 (m k : ℕ) (hk : k ≤ 3*(m+1)+1) (h : k % 3 ≠ 2) :
    0 < weight m 0 k := by
  rw [(first m k).1,mul_add, mul_one,coeff_add,← pow_one (X : ℝ[X]),coeff_mul_X_pow',pow_one,
    coeff_base,coeff_base]
  rcases (show 3 ∣ k ∨ (1 ≤ k ∧ 3 ∣ k-1) by omega) with h|⟨h,h'⟩
  · rw [ite_eq_left h]
    apply add_pos_of_nonneg_of_pos
    · split_ifs <;> positivity
    exact_mod_cast Nat.choose_pos (show k/3 ≤ m+1 by omega)
  rw [ite_eq_left h,ite_eq_left h']
  apply add_pos_of_pos_of_nonneg
  · exact_mod_cast Nat.choose_pos (show (k-1)/3 ≤ m+1 by omega)
  split <;> positivity

private theorem mod2 (m k : ℕ) (hk : k ≤ 3*(m+1)+1) (h : k % 3 = 2) :
    0 ≤ weight m 0 k ∧ 0 < weight m 2 k := by
  constructor
  · rw [(first m k).1,mul_add,mul_one,coeff_add,← pow_one (X:ℝ[X]),coeff_mul_X_pow',pow_one,
      coeff_base,coeff_base]
    split_ifs <;> positivity
  have he : quad*(X+1) = X^3 + 1 := by unfold quad; ring
  unfold weight
  rw [show m+2-2=m by omega, pow_succ, mul_right_comm (quad^m) quad ((X+1)^m),
    ← mul_pow,he,← map_natCast C, coeff_mul_C,quad,mul_add,mul_sub,mul_one,coeff_add,
    coeff_sub,coeff_mul_X_pow', ← pow_one (X:ℝ[X]),coeff_mul_X_pow',pow_one,coeff_base,
    coeff_base,coeff_base]
  rw [ite_eq_left (by omega : 2 ≤ k),ite_eq_left (by omega : 3 ∣ k-2),
    ite_eq_left (by omega : 1 ≤ k), ite_eq_right (by omega : ¬ 3 ∣ k-1),
    ite_eq_right (by omega : ¬ 3 ∣ k),sub_zero,add_zero]
  exact mul_pos (by exact_mod_cast Nat.choose_pos (show (k-2)/3 ≤ m by omega))
    (by exact_mod_cast Nat.choose_pos (show 2 ≤ m+2 by omega))

private theorem positive_near (m k : ℕ) (hk : k ≤ 3*(m+1)+1) :
    ∀ᶠ r : ℝ in 𝓝 1, 1 < r → 0 < (poly (m+1) r).coeff k := by
  have hpos (j : ℕ) (hj : 0 < weight m j k) (s : ℕ) :
      ∀ᶠ r : ℝ in 𝓝 1, 0 < (∑ i ∈ Finset.range s, (r-1)^(i+1) * weight m (i+1+j) k)
        + weight m j k := by
    let f (r : ℝ) := (∑ i ∈ Finset.range s, (r-1)^(i+1) * weight m (i+1+j) k)
        + weight m j k
    have hf : Continuous f := by unfold f; fun_prop
    exact (hf.tendsto 1).eventually (eventually_gt_nhds (by simpa [f] using hj))
  by_cases h : k%3 = 2
  · obtain ⟨h₀,h₂⟩ := mod2 m k hk h
    filter_upwards [hpos 2 h₂ m] with r hr h'
    rw [coeff_expansion, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
    have he : 0 < (r-1)^2 * ((∑ i ∈ Finset.range m, (r-1)^(i+1) * weight m (i+1+2) k)
        + weight m 2 k) := mul_pos (sq_pos_of_pos (sub_pos.mpr h')) hr
    rw [mul_add, Finset.mul_sum] at he
    simp only [← mul_assoc, ← pow_add, Nat.add_comm 2] at he
    simpa only [pow_zero,one_mul,pow_one, Nat.zero_add, Nat.add_assoc, Nat.reduceAdd] using add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg he (mul_nonneg (sub_nonneg.mpr h'.le) (first m k).2)) h₀
  filter_upwards [hpos 0 (not_mod2 m k hk h) (m+2)] with r hr _
  rw [coeff_expansion, Finset.sum_range_succ']
  simpa using hr

/-- Both coefficient tests hold on some interval immediately to the right of 1. -/
theorem near_one (m : ℕ) (hm : 0 < m) :
    ∀ᶠ r : ℝ in 𝓝 1, 1 < r → ∀ k, k ≤ 3*m+1 →
      0 < (poly m r).coeff k ∧ 0 < (poly m (r^2)).coeff k := by
  obtain _|m := m
  · omega
  have h : ∀ᶠ r : ℝ in 𝓝 1, ∀ k : Fin (3*(m+1)+2), 1 < r →
      0 < (poly (m+1) r).coeff k.val := by
    exact eventually_all.mpr fun k => positive_near m k (by omega)
  have ht : Tendsto (fun r : ℝ => r^2) (𝓝 1) (𝓝 1) := by
    simpa using (continuous_pow 2 : Continuous fun r : ℝ => r^2).tendsto 1
  filter_upwards [h,ht.eventually h] with r hr hs hr' k hk
  exact ⟨hr ⟨k,by omega⟩ hr', hs ⟨k,by omega⟩ (by nlinarith)⟩

open Matrix

private theorem sum_matrix {p q n : ℕ} (h : p+q=n) (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix (Fin q) (Fin q) ℝ) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ,
      (-M).charpoly = (-A).charpoly * (-B).charpoly ∧
      (-(M*M)).charpoly = (-(A*A)).charpoly * (-(B*B)).charpoly := by
  let e : Fin p ⊕ Fin q ≃ Fin n := Fintype.equivOfCardEq (by simp [h])
  let T := fromBlocks A 0 0 B
  have he (V : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) :
      (-(V.submatrix e.symm e.symm)).charpoly = (-V).charpoly :=
    charpoly_reindex e (-V)
  refine ⟨T.submatrix e.symm e.symm,?_,?_⟩
  · rw [he]
    simp [T,fromBlocks_neg,charpoly_fromBlocks_zero₂₁]
  rw [submatrix_mul_equiv,he]
  simp [T,fromBlocks_multiply,fromBlocks_neg,charpoly_fromBlocks_zero₂₁]

private theorem repeated (m : ℕ) :
    ∃ B : Matrix (Fin (2*m)) (Fin (2*m)) ℝ,
      (-B).charpoly = quad^m ∧ (-(B*B)).charpoly = quad^m := by
  induction m with
  | zero => exact ⟨0,by simp⟩
  | succ m ih =>
    obtain ⟨B,h₁,h₂⟩ := ih
    let T : Matrix (Fin 2) (Fin 2) ℝ := !![0,-1;1,-1]
    have ht : (-T).charpoly = quad ∧ (-(T*T)).charpoly = quad := by
      simp [T,quad,charpoly_fin_two,trace_fin_two,det_fin_two]
    obtain ⟨M,e,f⟩ := sum_matrix (show 2*m+2 = 2*(m+1) by omega) B T
    exact ⟨M,by rw [e,h₁,ht.1,pow_succ],by rw [f,h₂,ht.2,pow_succ]⟩

private theorem realize (m : ℕ) (r : ℝ) :
    ∃ A : Matrix (Fin (3*m+1)) (Fin (3*m+1)) ℝ,
      (-A).charpoly = poly m r ∧ (-(A*A)).charpoly = poly m (r^2) := by
  obtain ⟨B,h₁,h₂⟩ := repeated m
  let D := diagonal (fun _ : Fin (m+1) => r)
  obtain ⟨A,e,f⟩ := sum_matrix (show 2*m+(m+1)=3*m+1 by omega) B D
  refine ⟨A,?_,?_⟩
  · rw [e,h₁]
    unfold D
    rw [diagonal_neg,charpoly_diagonal]
    simp [poly]
  rw [f,h₂]
  unfold D
  rw [diagonal_mul_diagonal,diagonal_neg,charpoly_diagonal]
  simp [poly,sq]

private def root (m : ℕ) (r : ℝ) : Fin m ⊕ Fin m ⊕ Fin (m+1) → ℂ :=
  Sum.elim (fun _ => (1 + Complex.I*Real.sqrt 3)/2)
    (Sum.elim (fun _ => (1 - Complex.I*Real.sqrt 3)/2) (fun _ => -r))

private theorem factor (m : ℕ) (r : ℝ) (x : ℂ) :
    aeval x (poly m r) = ∏ i, (x - root m r i) := by
  have he : x^2-x+1 = (x-(1+Complex.I*Real.sqrt 3)/2) *
      (x-(1-Complex.I*Real.sqrt 3)/2) := by
    have hh : (↑(Real.sqrt 3) : ℂ)^2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    linear_combination (↑(Real.sqrt 3) : ℂ)^2/4 * Complex.I_sq - hh/4
  simp [poly,quad,Fintype.prod_sum_type,root, he, mul_pow,mul_assoc]

private theorem card_root (m : ℕ) (r : ℝ) (hr : 0 < r) :
    (Finset.univ.filter (fun i => 0 ≤ (root m r i).re)).card = 2*m := by
  rw [Finset.card_filter,Fintype.sum_sum_type,Fintype.sum_sum_type]
  norm_num [root,Complex.div_re,hr.not_ge,-Finset.sum_boole,two_mul]

/-- For each positive m the two coefficient tests allow 2m bad roots
in dimension 3m+1, attaining the largest possible even count. -/
theorem family (m : ℕ) (hm : 0 < m) :
    ∃ (A : Matrix (Fin (3*m+1)) (Fin (3*m+1)) ℝ)
      (v : Fin m ⊕ Fin m ⊕ Fin (m+1) → ℂ),
      (∀ i, i ≤ 3*m + 1 → 0 < (-A).charpoly.coeff i ∧
        0 < (-(A*A)).charpoly.coeff i) ∧
      (∀ z : ℂ, aeval z (-A).charpoly = ∏ i, (z - v i)) ∧
      (Finset.univ.filter (fun i => 0 ≤ (v i).re)).card = 2*m := by
  obtain ⟨r,hp,hr⟩ := (((near_one m hm).filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi 1))).and self_mem_nhdsWithin).exists
  obtain ⟨A,h₁,h₂⟩ := realize m r
  refine ⟨A,root m r,?_,?_,card_root m r (zero_lt_one.trans hr)⟩
  · rw [h₁,h₂]
    exact hp hr
  rw [h₁]
  exact factor m r

end Sharp
end
end MF31.Angular

#print axioms MF31.Angular.Sharp.family

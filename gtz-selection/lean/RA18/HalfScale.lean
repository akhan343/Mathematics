module
public import RA18.HalfDefs
@[expose] public section

/-! Arithmetic for passage from arbitrary large balanced sizes to a
fixed parent. Choose a sufficiently large multiple of the parent rank
and use at most one incomplete block for padding. -/

open Matrix Finset Filter Topology
noncomputable section
namespace RA18.Half
variable {n k N D L : ℕ} {C : ℝ}

def cost (N L k : ℕ) (B : ℝ) :=
  (1+B*(1+((2*N+k:ℕ):ℝ)*(1/((N:ℝ)*L))))/((N:ℝ)*L)

def approx (n L : ℕ) (C : ℝ) :=
  (L:ℝ)⁻¹ + C * (n + 3*(L:ℝ)⁻¹) * (1+3*(L:ℝ)⁻¹)

theorem cost_le (hc : 0 < C) (hL : 0 < L) (hN : 0 < N) (hk : k ≤ N)
    (hd : D ≤ N*(L*n+3)) : cost N L k (C*D) ≤ approx n L C := by
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hk' : (k:ℝ) ≤ N := by exact_mod_cast hk
  have hd' : (D:ℝ) ≤ N*((L:ℝ)*n+3) := by exact_mod_cast hd
  have h1 : 1 / ((N:ℝ)*L) ≤ (L:ℝ)⁻¹ := by
    rw [one_div]
    exact inv_anti₀ hL' (le_mul_of_one_le_left hL'.le hN1)
  have h2 : (D:ℝ) / (N*L:ℝ) ≤ n + 3*(L:ℝ)⁻¹ := by
    rw [div_le_iff₀ (by positivity : 0 < (N:ℝ)*L)]
    exact hd'.trans_eq (by field_simp)
  have h3 : ((2*N+k:ℕ):ℝ)*(1/((N:ℝ)*L)) ≤ 3*(L:ℝ)⁻¹ := by
    push_cast
    field_simp
    linarith
  unfold cost approx
  rw [add_div]
  refine add_le_add h1 ?_
  rw [mul_div_right_comm,mul_div_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h2 hc.le) (by linarith only [h3])
    (by positivity) (by positivity)

theorem leakage (hc : 0 < C) (hN : 0 < N) (hk : 2*k < N)
    (hd : D ≤ N*(L*n+3)) (hh : 4*C*(L*n+3:ℝ)*k^2 < N) :
    2*(C*D)*((k:ℝ)/N)^2 < 1 - (k:ℝ)/N := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hk' : 2*(k:ℝ) < N := by exact_mod_cast hk
  have hd' : (D:ℝ) ≤ N*((L:ℝ)*n+3) := by exact_mod_cast hd
  have h1 : (k:ℝ)/N < 1/2 := by rw [div_lt_iff₀ hN']; linarith
  have h2 : 2*(C*D)*((k:ℝ)/N)^2 < 1/2 := by
    apply lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hd' hc.le) (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _))
    field_simp
    linarith only [hh]
  linarith

theorem prepare (hk : 0 < k) (hL : 0 < L) (hc : 0 < C)
    (h : ∃ᶠ j : ℕ in atTop, FlatAt j (C*j)) :
    ∃ N D : ℕ, k ∣ N ∧ k < N ∧ 0 < D ∧ N*L*n + 2*N ≤ D ∧
      FlatAt D (C*D) ∧ 2*(C*D)*((k:ℝ)/N)^2 < 1 - (k:ℝ)/N ∧
      cost N L k (C*D) ≤ approx n L C := by
  let b := k*(L*n+2)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨j,hj⟩ := exists_nat_gt (4*C*(L*n+3:ℝ)*k^2)
  obtain ⟨D,hD,hf⟩ := frequently_atTop.mp h ((j+2*k+b+1)*b)
  let N := D/b*k
  have hl : j+2*k+b+1 ≤ N :=
    ((Nat.le_div_iff_mul_le hb).mpr hD).trans (Nat.le_mul_of_pos_right _ hk)
  have he : N*(L*n+2) = D/b*b := by unfold N b; ring
  have h0 : N*(L*n+2) ≤ D := by rw [he]; exact Nat.div_mul_le_self _ _
  have h1 : D < N*(L*n+2)+b := by
    rw [he, Nat.mul_comm (D/b)]
    have := Nat.div_add_mod D b
    have := Nat.mod_lt D hb
    omega
  have hd : D ≤ N*(L*n+3) := by
    rw [show N*(L*n+3) = N*(L*n+2) + N by ring]
    omega
  have hN : 0 < N := by omega
  refine ⟨N,D,dvd_mul_left _ _,by omega,lt_of_lt_of_le (by positivity) h0,?_,hf,
    leakage hc hN (by omega) hd (hj.trans_le (by exact_mod_cast (by omega : j ≤ N))),
    cost_le hc hL hN (by omega) hd⟩
  exact (show N*L*n+2*N = N*(L*n+2) by ring).le.trans h0

theorem limit {U : Frame (Fin n) k} (h : ∀ L : ℕ, 0 < L → Uniform.Wins U (approx n L C)) :
    Uniform.Wins U (C*n) := by
  have h0 : Tendsto (fun L : ℕ => (L:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hf : Continuous (fun t : ℝ => t+C*(n+3*t)*(1+3*t)) := by fun_prop
  have ht : Tendsto (fun L => approx n L C) atTop (𝓝 (C*n)) := by
    simpa only [Function.comp_def,approx,mul_zero,add_zero,zero_add,mul_one]
      using (hf.tendsto 0).comp h0
  exact (Uniform.closed (U := U)).mem_of_tendsto ht
    ((eventually_gt_atTop 0).mono h)

#print axioms prepare
end RA18.Half

import KE01.TerminalStep
import KE01.ScheduleTrial

/-! # Connecting the integer trial schedule to the sampling bounds -/

noncomputable section
open Matrix Finset
namespace KE01.TracePower
open KE01.Stack
variable {n j i : ℕ}

/-- Parameters fixed before any sampling on a single reached trial. -/
structure Trial (n : ℕ) where
  A : Mat n
  k : ℕ
  L : ℕ
  B : ℕ
  J : ℕ
  baseShift : ℝ
  θ : ℝ
  unit : IsUnit A.det
  hk : 1 ≤ k
  hkn : k < n
  hL : 10 ≤ L
  hB : 4 ≤ B
  hJ : J ≤ L
  hn : n+n ≤ 2^L
  ht : 0 < θ
  hs : θ^2 * (n+(n+n) : ℕ) ≤ 1/400
  hu : 0 < baseShift
  htail : sv A k ^2 ≤ baseShift

namespace Trial
variable (D : Trial n)

def R := Schedule.rounded n (nnz D.A) D.k
def T := Schedule.depth D.B D.R
def ρ (i : ℕ) : ℝ := Schedule.rhoN D.B D.R i
def v (i : ℕ) : ℝ := D.baseShift * D.ρ i
def γ (i : ℕ) : ℝ := if i < D.T then D.ρ (i+1) / D.ρ i else 4
def X (i : ℕ) : Mat n := if i < D.T then D.A else endpoint D.A D.R D.k
def up (j : ℕ) : ℝ := 4^j * D.v D.T
def cap (i : ℕ) : ℝ := insideCap (nnz D.A) D.k D.L i D.B (D.ρ i)

def tiny (n : ℕ) : ℝ := 1/(n:ℝ)^10

theorem hN : n ≤ nnz D.A := Cubic.dim_le_nnz D.unit
theorem hn' : n ≤ 2^D.L := (Nat.le_add_right _ _).trans D.hn
theorem dim (D : Trial n) : 2 ≤ n := D.hk.trans_lt D.hkn
theorem Bgt : 1 < D.B := lt_of_lt_of_le (by decide) D.hB
theorem Rgt : 1 < D.R := Schedule.rounded_gt_one D.hk D.hkn D.hN
theorem cover : n ≤ D.k * D.R ∨ nnz D.A ≤ D.k*D.R^2 := Schedule.rounded_size D.hk
theorem Tpos : 1 ≤ D.T := Schedule.depth_pos D.Bgt D.Rgt
theorem Tle : D.T ≤ D.L := Schedule.depth_le D.hB (Schedule.rounded_le D.hk D.hn')

theorem hs' : D.θ^2 * (n+n : ℕ) ≤ 1/400 :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega : n+n ≤ n+(n+n)))
    (sq_nonneg D.θ)).trans D.hs

theorem floor_spec : (1/4)^(5*D.L) ≤ tiny n ∧ tiny n ≤ 1 :=
  rounding_floor ((by decide : 1 ≤ 2).trans D.dim) D.hn'

theorem floor_n (D : Trial n) : (n:ℝ)*tiny n ≤ 1 := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast D.dim
  have hp : 0 < (n:ℝ) := by linarith
  rw [tiny,mul_one_div,div_le_iff₀ (by positivity),one_mul]
  simpa using pow_le_pow_right₀ (show 1 ≤ (n:ℝ) by linarith) (show 1 ≤ 10 by omega)

theorem floor_rho (i : ℕ) : tiny n * D.ρ i ≤ 1 := by
  have h : (2:ℝ) ≤ n := by exact_mod_cast D.dim
  have hp : 0 < (n:ℝ) := by linarith
  have hk' : 1 ≤ (D.k:ℝ) := by exact_mod_cast D.hk
  have hr : D.ρ i ≤ (D.R:ℝ) := Nat.cast_le.mpr (min_le_right _ _)
  have hr' : (D.R:ℝ) ≤ 4*((n:ℝ)/D.k) :=
    (Schedule.rounded_spec D.hk D.hkn D.hN).2.le.trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  rw [tiny,one_div,inv_mul_eq_div,div_le_iff₀ (by positivity),one_mul]
  refine hr.trans (hr'.trans ?_)
  calc
    _ ≤ 4*(n:ℝ) := mul_le_mul_of_nonneg_left (div_le_self hp.le hk') (by norm_num)
    _ ≤ (n:ℝ)^3 := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right (by nlinarith) hp.le
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)

theorem rho_pos (i) : 0 < D.ρ i := by
  unfold ρ
  exact_mod_cast Schedule.rhoN_pos D.Bgt.le D.Rgt.le i

theorem shift_pos (i) : 0 < D.v i := mul_pos D.hu (D.rho_pos i)
theorem up_pos (j) : 0 < D.up j := mul_pos (by positivity) (D.shift_pos _)
theorem next (hi : i < D.T) : D.γ i * D.v i = D.v (i+1) := by
  have hp := D.rho_pos i
  rw [γ,ite_eq_left hi,v,v]
  field_simp

theorem ge_one (i : ℕ) : 1 ≤ D.γ i := by
  rw [γ]
  split
  · exact (one_le_div (D.rho_pos i)).mpr
      (Nat.cast_le.mpr (Schedule.rhoN_mono D.Bgt.le D.R (Nat.le_succ _)))
  · norm_num

theorem ratio (i : ℕ) : D.γ i ≤ (D.B:ℝ)^(2*i+1) := by
  rw [γ]
  split
  next hi =>
    rw [div_le_iff₀ (D.rho_pos i)]
    unfold ρ
    exact_mod_cast Schedule.ratio_bound D.Bgt hi
  next =>
    have h : (4:ℝ) ≤ D.B := by exact_mod_cast D.hB
    refine h.trans ?_
    simpa using pow_le_pow_right₀ (show 1 ≤ (D.B:ℝ) by linarith) (show 1 ≤ 2*i+1 by omega)

theorem up_tail (j) : D.R * sv D.A D.k ^2 ≤ D.up j := by
  have he : D.ρ D.T = (D.R:ℝ) := by rw [ρ,T,Schedule.rhoN_last D.Bgt]
  refine le_trans ?_ (le_mul_of_one_le_left (D.shift_pos D.T).le
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n:=j)))
  rw [v,he,mul_comm D.baseShift]
  exact mul_le_mul_of_nonneg_left D.htail (by positivity)

theorem prev (hi : i < D.T) :
    D.X (i+1) = D.A ∨
    (D.X (i+1) = endpoint D.A D.R D.k ∧ D.R * sv D.A D.k^2 ≤ D.γ i * D.v i) := by
  rw [X,D.next hi]
  split
  · exact Or.inl rfl
  next hh =>
    have he : i+1 = D.T := by omega
    rw [he]
    exact Or.inr ⟨rfl,by simpa only [up,pow_zero,one_mul] using D.up_tail 0⟩

theorem budget (i) :
    edgeMean n (nnz D.A) D.k D.L (sv D.A D.k^2) (D.v i) (D.γ i) (D.γ (i+1)) (tiny n)
      ≤ allowance D.L * D.cap i := by
  have hg : D.γ (i+1) ≤ (D.B:ℝ)^(2*i+3) := by
    rw [show 2*i+3 = 2*(i+1)+1 by omega]
    exact D.ratio _
  have hb : D.ρ i * sv D.A D.k^2 ≤ D.v i := by
    rw [v,mul_comm D.baseShift]
    exact mul_le_mul_of_nonneg_left D.htail (D.rho_pos _).le
  exact interior_budget D.hN D.hk D.hL (by exact_mod_cast D.Bgt.le)
    (D.rho_pos _) (D.shift_pos _) (D.ge_one _) (D.ge_one _) (D.ratio i) hg hb (D.floor_rho _)

theorem start_shift : D.up 0 = D.v D.T := by simp [up]
theorem top_ratio : D.γ D.T = 4 := by simp [γ]
theorem top_matrix : D.X D.T = endpoint D.A D.R D.k := by simp [X]

theorem interior_cap_pos (i) : 0 < D.cap i :=
  insideCap_pos D.hk D.hL (by exact_mod_cast D.Bgt.le) (D.rho_pos _)

open KE01.Power

private theorem theta_bound {L : ℕ} (hL : 10 ≤ L) (hn : n ≤ 2^L) :
    ((1:ℝ)/2^(200*L))^2 * (n+(n+n) : ℕ) ≤ 1/400 := by
  rw [one_div, inv_pow,inv_mul_eq_div,← pow_mul,
    div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  have h : (n:ℝ) ≤ 2^L := by exact_mod_cast hn
  push_cast
  calc
    _ ≤ (2:ℝ)^11 * 2^L := by linarith only [h,Nat.cast_nonneg (α := ℝ) n]
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem double_budget {ε : ℝ} (hn : 0 < n) (j : ℕ)
    (he : 0 < ε) (he' : ε < 1/2) : n+n ≤ 2^(Power.budget n j ε) := by
  have h := (budget_spec hn 0 he he').2.1
  by_cases hj : j = 0
  · subst j
    have h₁ := (Cubic.doubling_spec hn he he').1
    have hm : (n:ℝ) ≤ 2^(Cubic.doublings n ε) :=
      h₁.trans (mul_le_of_le_one_right (by positivity) (by linarith))
    have hn' : n ≤ 2^(Cubic.doublings n ε) := by exact_mod_cast hm
    rw [← two_mul, Power.budget, Nat.add_zero,pow_add]
    exact Nat.mul_le_mul (by decide) hn'
  · rw [← two_mul]
    refine (Nat.mul_le_mul_left 2 h).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by unfold Power.budget; omega)

/-- Specialize all parameters to a reached trial with the original
tail bound. This definition constructs every numerical side condition. -/
def ofReached {A : Mat n} {k C j : ℕ} {κ ε : ℝ} (hk : 1 ≤ k) (hkn : k < n)
    (hA : IsUnit A.det) (h : Normalized A) (hκ : 1 ≤ κ)
    (htail : sv A k ≤ κ * sv A (n-1)) (hj : Reached A j)
    (he : 0 < ε) (he' : ε < 1/2) (hC : 2 ≤ C) : Trial n := by
  let L := Power.budget n j ε
  let B := Schedule.base C L
  let R := Schedule.rounded n (nnz A) k
  let u := Schedule.shift n j B R (Schedule.depth B R) κ
  have hn : 0 < n := by omega
  have hL : 10 ≤ L := by unfold L Power.budget; omega
  have hB : 4 ≤ B := (Schedule.base_spec hC (by omega : 1 ≤ L)).1
  have hR : 1 < R := Schedule.rounded_gt_one hk hkn (Cubic.dim_le_nnz hA)
  have hu : scale n j ≤ u := Schedule.shift_floor hn hκ (by omega) hR.le
  have hJ := (Schedule.ascent_spec hu).1
  have hp := scale_pos hn j
  have hκ' : 0 < κ := by linarith
  exact ⟨A,k,L,B,Schedule.ascent n j u,16*κ^2*scale n j,1/2^(200*L),hA,hk,hkn,hL,hB,
    hJ.trans (by unfold L Power.budget; omega),double_budget hn j he he',by positivity,
    theta_bound hL (budget_spec hn j he he').2.1,by positivity,(trial_bounds hkn hA h htail hj).2.1⟩

end Trial
end KE01.TracePower

import KE01.Metered

/-! # Schedule for a terminal power filter
At the new cutoff use a first, complete chain only to generate the probes.
The second chain pays for a width-k power filter at its top. -/
noncomputable section
open Matrix Finset
open scoped Classical
namespace KE01.TracePower.Early
open Power Switch Stack Recursive
variable {n j i : ℕ}
section
variable {κ : ℝ} {k : ℕ}

private theorem exists_cut (k : ℕ) (hκ : 1 ≤ κ) :
    ∃ e : ℕ, (k:ℝ) ≤ (4:ℝ)^(e+1)*κ := by
  use k
  have hk := Nat.lt_two_pow_self (n:=k)
  have ht : k ≤ 4^(k+1) := hk.le.trans ((Nat.pow_le_pow_left (by decide : 2 ≤ 4) k).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)))
  exact le_trans (by exact_mod_cast ht : (k:ℝ) ≤ 4^(k+1)) (le_mul_of_one_le_right (by positivity) hκ)

def exponent (k : ℕ) (κ : ℝ) :=
  if h : 1 ≤ κ then Nat.find (exists_cut k h) + 1 else 1

def cut (k : ℕ) (κ : ℝ) := 4^exponent k κ

theorem cut_spec (hκ : 1 ≤ κ) (hk : κ ≤ k) :
    4 ≤ cut k κ ∧ (k:ℝ) ≤ cut k κ * κ ∧ (cut k κ:ℝ)*κ ≤ 4*k := by
  simp only [cut,exponent,dite_eq_left hκ,Nat.cast_pow,Nat.cast_ofNat]
  refine ⟨Nat.le_self_pow (by omega) _, Nat.find_spec (exists_cut k hκ),?_⟩
  rw [pow_succ',mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  generalize he : Nat.find (exists_cut k hκ) = e
  cases e with
  | zero => simpa
  | succ i =>
    exact le_of_not_ge (Nat.find_min (exists_cut k hκ) (m:=i) (by omega))

end

structure Params (n : ℕ) where
  d : Input n
  l : ℕ
  reached : Reached d.A l
  small : d.κ ≤ d.k

namespace Params
variable (p : Params n)

abbrev A := p.d.A
abbrev k := p.d.k
abbrev κ := p.d.κ
abbrev L := budget n p.l p.d.ε
abbrev B := Schedule.base 2000000 p.L
def R := cut p.k p.κ
def T := Schedule.depth p.B p.R
def ρ (i : ℕ) : ℝ := Schedule.rhoN p.B p.R i
def u := baseShift (scale n p.l) p.κ
def v (i : ℕ) := p.u * p.ρ i
def γ (i : ℕ) := p.ρ (i+1) / p.ρ i
def cap (i : ℕ) := insideCap (nnz p.A) p.k p.L i p.B (p.ρ i)
def topCap := insideCap (nnz p.A) p.k p.L 0 p.B p.R

include p in
theorem hn : 2 ≤ n := p.d.hk.trans_lt p.d.hkn
include p in
theorem positive : 1 ≤ n := (by decide : 1 ≤ 2).trans p.hn
theorem hN : n ≤ nnz p.A := Cubic.dim_le_nnz p.d.unit
theorem hL : 10 ≤ p.L := by unfold L budget; omega
theorem hl : 1 ≤ p.L := le_trans (by decide : 1 ≤ 10) p.hL
theorem hB : 4 ≤ p.B := (Schedule.base_spec (by decide : 2 ≤ 2000000) p.hl).1
theorem Bgt : 1 < p.B := lt_of_lt_of_le (by decide) p.hB
theorem base : (2000000*p.L)^2 ≤ p.B := (Schedule.base_spec (by decide : 2 ≤ 2000000) p.hl).2.1
theorem cut_low : (p.k:ℝ) ≤ p.R*p.κ := (cut_spec p.d.bound p.small).2.1
theorem cut_high : (p.R:ℝ)*p.κ ≤ 4*p.k := (cut_spec p.d.bound p.small).2.2
theorem Rgt : 1 < p.R := lt_of_lt_of_le (by decide) (cut_spec p.d.bound p.small).1
theorem Rle : p.R ≤ 4*n := by
  have h : (p.R:ℝ) ≤ 4*p.k := (le_mul_of_one_le_right (by positivity) p.d.bound).trans p.cut_high
  exact (show p.R ≤ 4*p.k by exact_mod_cast h).trans (Nat.mul_le_mul_left 4 p.d.hkn.le)
theorem dim : n ≤ 2^p.L := (budget_spec p.positive p.l p.d.lo p.d.hi).2.1
theorem Tle : p.T ≤ p.L := by
  apply Schedule.depth_le p.hB
  have h := p.Rle
  have hd := p.dim
  have h2 : 4*2^p.L ≤ 4^p.L := by
    have ht := p.hL
    rw [show 4^(p.L) = 2^p.L * 2^p.L by rw [← mul_pow]; norm_num]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ p.L))
  omega


theorem ρpos (i) : 0 < p.ρ i := by
  unfold ρ
  exact_mod_cast Schedule.rhoN_pos p.Bgt.le p.Rgt.le i

theorem shift (i) : 0 < p.v i :=
  mul_pos ((scale_pos p.positive p.l).trans_le
    (le_baseShift (scale_pos p.positive p.l) p.d.bound)) (p.ρpos i)

theorem next (i) : p.γ i * p.v i = p.v (i+1) := by
  have hp := p.ρpos i
  unfold γ v
  field_simp

theorem ge_one (i) : 1 ≤ p.γ i :=
  (one_le_div (p.ρpos i)).mpr (Nat.cast_le.mpr (Schedule.rhoN_mono p.Bgt.le p.R (Nat.le_succ i)))

theorem ratio {i} (hi : i < p.T) : p.γ i ≤ (p.B:ℝ)^(2*i+1) := by
  rw [γ,div_le_iff₀ (p.ρpos i)]
  unfold ρ
  exact_mod_cast Schedule.ratio_bound p.Bgt hi

theorem ρlast : p.ρ p.T = (p.R:ℝ) := by rw [ρ,T,Schedule.rhoN_last p.Bgt]

theorem start : p.v 0 = p.u := by simp [v,ρ,Schedule.rhoN_start _ p.Rgt.le]

theorem scale_ok (i) : Scale n p.L p.l (p.v i) := by
  have hu := le_baseShift (scale_pos p.positive p.l) p.d.bound
  refine ⟨p.positive,p.hl,by unfold L budget; omega,p.dim,hu.trans ?_⟩
  exact shift_min p.Bgt.le p.Rgt.le ((scale_pos p.positive p.l).trans_le hu) i

theorem tail (i) : p.ρ i * sv p.A p.k^2 ≤ p.v i := by
  rw [v,mul_comm p.u]
  exact mul_le_mul_of_nonneg_left
    (trial_bounds p.d.hkn p.d.unit p.d.norm p.d.tail p.reached).2.1 (p.ρpos _).le

def boost : Input n :=
  let c : ℝ := 2^exponent p.k p.κ
  have ht : (1:ℝ) ≤ c := one_le_pow₀ (by norm_num)
  have hs : p.κ ≤ c*p.κ := le_mul_of_one_le_left (zero_le_one.trans p.d.bound) ht
  { p.d with
    κ := c*p.κ
    bound := p.d.bound.trans hs
    tail := p.d.tail.trans (mul_le_mul_of_nonneg_right hs (sv_nn _ _)) }

def D := p.boost.trial (j:=p.l) p.reached

theorem context : p.D.Context p.l := p.boost.context (j:=p.l) p.reached

theorem terminal : p.D.baseShift = p.v p.T := by
  change 16*((2:ℝ)^exponent p.k p.κ * p.κ)^2*scale n p.l = _
  rw [v,p.ρlast,u,baseShift,mul_pow,← pow_mul,mul_comm (exponent p.k p.κ),
    pow_mul,show (2:ℝ)^2 = 4 by norm_num,R,cut,Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem floorρ (i) : Trial.tiny n * p.ρ i ≤ 1 := by
  have hn : (2:ℝ) ≤ n := by exact_mod_cast p.hn
  have hn' : 0 < (n:ℝ) := by linarith
  have h : p.ρ i ≤ (4:ℝ)*n := by
    unfold ρ
    exact_mod_cast (min_le_right (p.B^(i^2)) p.R).trans p.Rle
  rw [Trial.tiny,one_div,inv_mul_eq_div,div_le_iff₀ (by positivity),one_mul]
  refine h.trans ?_
  calc
    _ ≤ (n:ℝ)^3 := by rw [pow_succ]; exact mul_le_mul_of_nonneg_right (by nlinarith) hn'.le
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)

theorem γbound (i : ℕ) : p.γ i ≤ (p.B:ℝ)^(2*i+1) := by
  by_cases hi : i < p.T
  · exact p.ratio hi
  have h₀ : (p.R:ℝ) ≤ p.ρ i := p.ρlast.ge.trans
    (Nat.cast_le.mpr (Schedule.rhoN_mono p.Bgt.le p.R (le_of_not_gt hi)))
  have h₁ : p.ρ (i+1) ≤ (p.R:ℝ) := Nat.cast_le.mpr (min_le_right _ _)
  exact ((div_le_one (p.ρpos _)).mpr (h₁.trans h₀)).trans
    (one_le_pow₀ (by exact_mod_cast p.Bgt.le))

theorem γlast : p.γ p.T = 1 := by
  refine le_antisymm ?_ (p.ge_one _)
  rw [γ, div_le_one (p.ρpos _), p.ρlast]
  exact Nat.cast_le.mpr (min_le_right _ _)

theorem warm_ratio : p.D.γ 0 ≤ (p.B:ℝ)^3 := by
  have hb : (1:ℝ) ≤ p.B := by exact_mod_cast p.Bgt.le
  exact (p.D.ratio 0).trans (pow_le_pow_right₀ hb (by decide))

theorem recurrence (i) :
    edgeMean n (nnz p.A) p.k p.L (sv p.A p.k^2) (p.v i) (p.γ i) (p.γ (i+1))
      (Trial.tiny n) ≤ allowance p.L * p.cap i := by
  have hg := p.γbound (i+1)
  rw [show 2*(i+1)+1 = 2*i+3 by omega] at hg
  exact interior_budget p.hN p.d.hk p.hL (by exact_mod_cast p.Bgt.le) (p.ρpos _)
    (p.shift _) (p.ge_one _) (p.ge_one _) (p.γbound _) hg (p.tail _) (p.floorρ _)

theorem top :
    edgeMean n (nnz p.A) p.k p.L (sv p.A p.k^2) (p.v p.T) 1 (p.D.γ 0) (Trial.tiny n)
    ≤ allowance p.L * p.topCap := by
  have hb : (1:ℝ) ≤ p.B := by exact_mod_cast p.Bgt.le
  have hr := p.ρpos p.T
  have ht := p.tail p.T
  have hf := p.floorρ p.T
  rw [p.ρlast] at hr ht hf
  exact interior_budget p.hN p.d.hk p.hL hb hr (p.shift _) le_rfl (p.D.ge_one 0)
    (one_le_pow₀ hb) p.warm_ratio ht hf

end Params
end KE01.TracePower.Early

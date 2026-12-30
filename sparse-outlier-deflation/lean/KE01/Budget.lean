import KE01.Interior

/-! # Explicit arithmetic size caps in the supergeometric schedule -/

noncomputable section
open Matrix Finset
namespace KE01.TracePower
open KE01.Stack
variable {n N k L i : ℕ} {f ρ b u v g a ℓ h H B : ℝ}

def insideCap (N k L i : ℕ) (B ρ : ℝ) : ℝ :=
  10^30*(L:ℝ)^10 * B^(4*i+6) * (N/ρ + (k:ℝ)^2)

def finalCap (k L : ℕ) : ℝ := 10^30*(L:ℝ)^10 * k

theorem insideCap_pos (hk : 1 ≤ k) (hL : 10 ≤ L) (hB : 1 ≤ B) (hρ : 0 < ρ) :
    0 < insideCap N k L i B ρ := by
  have hb : 0 < B := by linarith
  have hl : 0 < L := by omega
  have hk' : 0 < k := by omega
  unfold insideCap
  positivity

theorem finalCap_pos (hk : 1 ≤ k) (hL : 10 ≤ L) : 0 < finalCap k L := by
  have hl : 0 < L := by omega
  have hk' : 0 < k := by omega
  unfold finalCap
  positivity

private theorem scale_term (hρ : 0 < ρ) (hv : 0 < v) (hgv : g*ρ*b ≤ v) :
    g*(4*b/v) ≤ 4/ρ ∧ g*(8*b/v) ≤ 8/ρ := by
  constructor <;> rw [← mul_div_assoc, div_le_div_iff₀ hv hρ] <;> linarith only [hgv]

private theorem slot_bound (hn : n ≤ N) (hk : 1 ≤ k) (hρ : 0 < ρ) (hv : 0 < v)
    (hh : 1 ≤ h) (hH : 1 ≤ H) (hg : g ≤ H) (hgv : g*ρ*b ≤ v) (hf : 4*f*ρ ≤ h) :
    rowBound n k b v (h*g) f ≤ 5 * (h^2*H*(N/ρ + (k:ℝ)^2)) ∧
    colBound n k b v (h*g) f ≤ 9 * (h^2*H*(N/ρ + (k:ℝ)^2)) := by
  have hh0 : 0 < h := by linarith
  have hm : h ≤ h^2*H := (show h ≤ h^2 by nlinarith).trans (le_mul_of_one_le_right
    (sq_nonneg _) hH)
  have hH0 : 0 < H := by linarith
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ht : h*g*k ≤ h^2*H*(k:ℝ)^2 := by
    refine mul_le_mul (b := h^2*H) ?_ (by nlinarith) (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_left hg hh0.le).trans
      (mul_le_mul_of_nonneg_right (show h ≤ h^2 by nlinarith) hH0.le)
  have hd : (n:ℝ)*(h/ρ) ≤ h^2*H*(N/ρ) := by
    rw [← mul_div_assoc, ← mul_div_assoc, mul_comm (n:ℝ)]
    exact div_le_div_of_nonneg_right (mul_le_mul hm (by exact_mod_cast hn)
      (by positivity) (by positivity)) hρ.le
  have hf' : 4*f ≤ h/ρ := (le_div_iff₀ hρ).mpr hf
  obtain ⟨hr,hc⟩ := scale_term hρ hv hgv
  have hr' : h*g*(4*b/v) + 4*f ≤ 5*(h/ρ) := by
    rw [mul_assoc]
    simp only [div_eq_mul_inv] at hr hf' ⊢
    linarith only [mul_le_mul_of_nonneg_left hr hh0.le,hf']
  have hc' : h*g*(8*b/v) + 4*f ≤ 9*(h/ρ) := by
    rw [mul_assoc]
    simp only [div_eq_mul_inv] at hc hf' ⊢
    linarith only [mul_le_mul_of_nonneg_left hc hh0.le,hf']
  have hnn : 0 ≤ (n:ℝ) := by positivity
  have hkk : 0 ≤ h^2*H*(k:ℝ)^2 := by positivity
  constructor
  · rw [rowBound]
    simp only [div_eq_mul_inv] at hr' hd ⊢
    linarith only [mul_le_mul_of_nonneg_left hr' hnn,ht,hd,hkk]
  · rw [colBound]
    linarith only [mul_le_mul_of_nonneg_left hc' hnn,ht,hd,hkk]

private theorem entry_bound (N k : ℕ) (hρ : 0 < ρ) (hu : 0 < u) (hv : 0 < v)
    (hh : 1 ≤ h) (hH : 1 ≤ H) (hg : 1 ≤ g) (hg' : g ≤ H) (hℓ : g*ℓ ≤ H)
    (hgu : g*ρ*b ≤ u) (hℓv : ℓ*ρ*b ≤ v) (hf : 4*f*ρ ≤ h) :
    entryBound N k b u v (h*ℓ) (h*g) f ≤ 18 * (h^2*H*(N/ρ+(k:ℝ)^2)) := by
  have hh0 : 0 < h := by linarith
  have hH0 : 0 < H := by linarith
  have hf' : 4*f/h*ρ ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hh0, one_mul]
    exact hf
  have he := scheduled_bound (N := N) (k := k) hu hv hρ hh (by linarith : 0 ≤ g) hgu hℓv hf'
  rw [mul_div_cancel₀ _ hh0.ne'] at he
  refine he.trans ?_
  have h1 := mul_le_mul_of_nonneg_right hℓ (sq_nonneg (k:ℝ))
  have h2 : (1+g)*N/ρ ≤ 2*H*N/ρ := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith) (by positivity)) hρ.le
  have h3 : H*(k:ℝ)^2 ≥ 0 := by positivity
  simp only [div_eq_mul_inv] at h2 ⊢
  linarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg h),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg h),mul_nonneg (sq_nonneg h) h3]

private theorem edge_mean_bound (hn : n ≤ N) (hk : 1 ≤ k) (hρ : 0 < ρ)
    (hu : 0 < u) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hh : 1 ≤ 16*((1000:ℝ)*L)) (hH : 1 ≤ H) (hg' : g ≤ H) (hℓ' : ℓ ≤ H)
    (hgg : g*g ≤ H) (hgℓ : g*ℓ ≤ H)
    (hbase : ρ*b ≤ u) (hf : 4*f*ρ ≤ 16*(1000*L)) :
    edgeMean n N k L b u g ℓ f ≤ 65 * ((16*(1000*L))^2*H*(N/ρ + (k:ℝ)^2)) := by
  have hg0 : 0 < g := by linarith
  have hl0 : 0 < ℓ := by linarith
  have hv := mul_pos hg0 hu
  have hw := mul_pos hl0 hv
  have hu' : g*ρ*b ≤ g*u := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hbase hg0.le
  have hv' : ℓ*ρ*b ≤ ℓ*(g*u) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbase.trans (le_mul_of_one_le_left hu.le hg)) hl0.le
  obtain ⟨hr,hc⟩ := slot_bound hn hk hρ hv hh hH hg' hu' hf
  have hy := (slot_bound hn hk hρ hw hh hH hℓ' hv' hf).1
  have h₁ := entry_bound N k hρ hv hv hh hH hg hg' hgg hu' hu' hf
  have h₂ := entry_bound N k hρ hv hw hh hH hg hg' hgℓ hu' hv' hf
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₀ : (1:ℝ) ≤ (16*(1000*L))^2*H*(N/ρ + (k:ℝ)^2) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hh) hH)
      ((one_le_pow₀ hk').trans (le_add_of_nonneg_left (by positivity)))
  unfold edgeMean multiplier
  dsimp only
  linarith only [h₀,hr,hy,hc,h₁,h₂]

private theorem allowance_cap (hL : 10 ≤ L) :
    65 * ((16*((1000:ℝ)*L))^2) ≤ allowance L * (10^30*L^10) := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hl' : 0 < (L:ℝ) := by linarith
  rw [allowance, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  have h := pow_le_pow_right₀ hl (show 8 ≤ 10 by omega)
  linarith only [h,show 0 ≤ (L:ℝ)^8 by positivity]

/-- The stated cap for any interior edge satisfying the two schedule
inequalities. In particular f may be n^(-10) whenever ρ ≤ n^10. -/
theorem interior_budget (hn : n ≤ N) (hk : 1 ≤ k) (hL : 10 ≤ L) (hB : 1 ≤ B)
    (hρ : 0 < ρ) (hu : 0 < u) (hg : 1 ≤ g) (hℓ : 1 ≤ ℓ)
    (hg' : g ≤ B^(2*i+1)) (hℓ' : ℓ ≤ B^(2*i+3)) (hbase : ρ*b ≤ u) (hf : f*ρ ≤ 1) :
    edgeMean n N k L b u g ℓ f ≤ allowance L * insideCap N k L i B ρ := by
  let H := B^(4*i+6)
  have hh0 : (10:ℝ) ≤ L := by exact_mod_cast hL
  have hh : 1 ≤ 16*((1000:ℝ)*L) := by linarith
  have hH : 1 ≤ H := one_le_pow₀ hB
  have hg0 : 0 < g := by linarith
  have hl0 : 0 < ℓ := by linarith
  have hg1 : g ≤ H := hg'.trans (pow_le_pow_right₀ hB (by omega))
  have hl1 : ℓ ≤ H := hℓ'.trans (pow_le_pow_right₀ hB (by omega))
  have hgg : g*g ≤ H := by
    refine le_trans (mul_le_mul hg' hg' hg0.le (hg0.le.trans hg')) ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hB (by omega)
  have hgl : g*ℓ ≤ H := by
    refine le_trans (mul_le_mul hg' hℓ' hl0.le (hg0.le.trans hg')) ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hB (by omega)
  have hf' : 4*f*ρ ≤ 16*(1000*L) := by linarith
  refine (edge_mean_bound hn hk hρ hu hg hℓ hh hH hg1 hl1 hgg hgl hbase hf').trans ?_
  unfold insideCap
  have hH0 : 0 < H := by linarith
  exact (show 65 * ((16*((1000:ℝ)*L))^2 * H * (N/ρ + (k:ℝ)^2)) =
      65 * (16*(1000*L))^2 * (H * (N/ρ + (k:ℝ)^2)) by ring).le.trans
    ((mul_le_mul_of_nonneg_right (allowance_cap hL)
      (show 0 ≤ H * (N/ρ + (k:ℝ)^2) by positivity)).trans (le_of_eq (by unfold H; ring)))

theorem terminal_budget (hk : 1 ≤ k) (hL : 10 ≤ L) (hf : (n:ℝ)*f ≤ 1) :
    5 * multiplier L 4 * k + n*(4*f) ≤ allowance L * finalCap k L := by
  have hh : (10:ℝ) ≤ L := by exact_mod_cast hL
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hl : 1 ≤ 16*((1000:ℝ)*L) := by linarith
  have he := mul_le_mul_of_nonneg_right (allowance_cap hL) (Nat.cast_nonneg (α := ℝ) k)
  unfold finalCap multiplier
  linarith only [hf,he,hk',mul_le_mul_of_nonneg_right (show 16*((1000:ℝ)*L) ≤
    (16*(1000*L))^2 by nlinarith) (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) k)]

end KE01.TracePower

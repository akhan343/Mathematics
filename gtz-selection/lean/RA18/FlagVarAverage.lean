module
public import RA18.FlagVarBridge
@[expose] public section

/-! Squared discrepancy estimates averaged with the squared Gram
determinant as weight. -/
noncomputable section
open Matrix Finset
namespace RA18.Volume.FlagVar
open RA18.Volume.Flags (vol)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r n : ℕ} {x c : ℝ}

def deviation (A : Frame ι r) (x : ℝ) (l k : ℕ) (B : Finset ι) :=
  defect (dualRows A B x) l k * vol A B

theorem deviation_le (A : Frame ι r) (hx : 0 < x) (l k : ℕ) (hl : l+k ≤ r) :
    energy r (deviation A x l k) ≤
    (x^l)^2 * (r.choose l:ℝ) * ((Fintype.card ι-(r-l)).choose l:ℝ) *
      energy (r-l) (drift A x l k) := by
  rw [mul_assoc ((x^l)^2*(r.choose l:ℝ)),energy,energy,← count_sdiff r l (by omega),
    Finset.mul_sum]
  refine sum_le_sum fun B hB => ?_
  have hb := (mem_powersetCard.mp hB).2
  have hw := weight_defect A B x hx l k (by omega)
  have hv : 0 ≤ deviation A x l k B := mul_nonneg (defect_nn _ _ _) (row_psd _ _)
  refine (pow_le_pow_left₀ hv hw 2).trans ?_
  have hq := cs (powersetCard l B) (fun J => |drift A x l k (B \ J)|)
  simp only [card_powersetCard,hb,sq_abs] at hq
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left hq (sq_nonneg _)

theorem Control.factor (h : Control n r x c) (l : ℕ) (hl : l ≤ 20) :
    (x^l)^2 * (r.choose l:ℝ) * ((n-(r-l)).choose l:ℝ) ≤ c^l := by
  have hr := h.hr
  have hm := h.hm
  have ht : ((n-(r-l):ℕ):ℝ) ≤ 2 * (n-(r:ℝ)) := by
    rw [← Nat.cast_sub (by omega : r ≤ n)]
    exact_mod_cast show n-(r-l) ≤ 2*(n-r) by omega
  have h₁ : (r.choose l:ℝ) ≤ (r:ℝ)^l := by exact_mod_cast Nat.choose_le_pow r l
  have h₂ : ((n-(r-l)).choose l:ℝ) ≤ (2 * (n-(r:ℝ)))^l := by
    exact le_trans (by exact_mod_cast Nat.choose_le_pow (n-(r-l)) l :
      ((n-(r-l)).choose l:ℝ) ≤ ((n-(r-l):ℕ):ℝ)^l)
      (pow_le_pow_left₀ (by positivity) ht l)
  have hp : 0 ≤ (n:ℝ) - r := sub_nonneg.mpr (by exact_mod_cast show r ≤ n by omega)
  calc
    _ ≤ (x^l)^2 * (r:ℝ)^l * (2 * (n-(r:ℝ)))^l :=
      mul_le_mul (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)) h₂ (by positivity) (by positivity)
    _ = (2 * r * (n-(r:ℝ)) * x^2)^l := by
      rw [← pow_mul,Nat.mul_comm,pow_mul,← mul_pow,← mul_pow]
      congr 1
      ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h.bound l

theorem Control.average (h : Control (Fintype.card ι) r x c)
    (A : Frame ι r) (ha : isotropic A (fun _ => 1)) (hx : 0 < x)
    (l k : ℕ) (hl : l+k ≤ 20) :
    energy r (deviation A x l k) ≤ (4*c)^40 * eta A x := by
  have hr := h.hr
  have hc := h.hc
  have he := eta_nn A x
  calc
    _ ≤ _ := deviation_le A hx l k (by omega)
    _ ≤ (4*c)^l * ((4*c)^(l+2*k) * eta A x) :=
      mul_le_mul ((h.factor l (by omega)).trans
        (pow_le_pow_left₀ (by linarith) (by linarith : c ≤ 4*c) l))
        (h.drift A ha l k hl) (energy_nn _ _) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith) (show l+(l+2*k) ≤ 40 by omega)) he

#print axioms Control.average
end RA18.Volume.FlagVar

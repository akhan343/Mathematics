module
public import RA18.FlagVarEnergy
@[expose] public section

/-! Propagating the first residual up to twenty levels. -/
noncomputable section
open Finset
namespace RA18.Volume.FlagVar
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r n : ℕ} {x c : ℝ}

structure Control (n r : ℕ) (x c : ℝ) : Prop where
  hr : 20 ≤ r
  hm : r+20 ≤ n
  hc : 1 ≤ c
  bound : 2 * r * (n-(r:ℝ)) * x^2 ≤ c

theorem Control.ratio_le (h : Control n r x c) (l : ℕ) (hl : l < 20) :
    ratio n (r-(l+1)) x ≤ c := by
  have hr := h.hr
  have hm := h.hm
  have hn : (r:ℝ) + 20 ≤ n := by exact_mod_cast hm
  have ht : ((l+1:ℕ):ℝ) ≤ 20 := by exact_mod_cast show l+1 ≤ 20 from hl
  have hu : (n:ℝ) - (r-(l+1):ℕ) ≤ 2 * (n-(r:ℝ)) := by
    rw [Nat.cast_sub (by omega : l+1 ≤ r)]
    linarith only [ht,hn]
  have hv : ((r-(l+1):ℕ):ℝ) + 1 ≤ r := by exact_mod_cast show r-(l+1)+1 ≤ r by omega
  unfold ratio
  refine le_trans ?_ h.bound
  rw [show 2 * (r:ℝ) * (n-(r:ℝ)) = 2 * (n-(r:ℝ)) * r by ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hu hv (by positivity) (by linarith only [hn])) (sq_nonneg _)

theorem Control.down (h : Control (Fintype.card ι) r x c) (l : ℕ) (hl : l < 20)
    (f : Finset ι → ℝ) :
    energy (r-(l+1)) (FlagVar.down x f) ≤ c * energy (r-l) f := by
  have hr := h.hr
  refine (down_le _ _ _).trans ?_
  rw [show r-(l+1)+1=r-l by omega]
  exact mul_le_mul_of_nonneg_right (h.ratio_le l hl) (energy_nn _ _)

theorem Control.up (h : Control (Fintype.card ι) r x c) (l : ℕ) (hl : l < 20)
    (f : Finset ι → ℝ) :
    energy (r-l) (FlagVar.up x f) ≤ c * energy (r-(l+1)) f := by
  have hr := h.hr
  have hu := up_le x (r-(l+1)) f
  rw [show r-(l+1)+1=r-l by omega] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (h.ratio_le l hl) (energy_nn _ _))

theorem Control.level (h : Control (Fintype.card ι) r x c)
    (A : Frame ι r) (ha : isotropic A (fun _ => 1)) (l : ℕ) (hl : l ≤ 20) :
    energy (r-l) (FlagVar.level A x l) ≤ c^l * M A 0 := by
  induction l with
  | zero => rw [energy_level]; simp
  | succ l ih =>
    have hr := h.hr
    rw [← down_level_energy A ha x l (by omega),pow_succ',mul_assoc]
    exact (h.down _ hl _).trans (mul_le_mul_of_nonneg_left (ih (by omega))
      (zero_le_one.trans h.hc))

theorem Control.residual (h : Control (Fintype.card ι) r x c)
    (A : Frame ι r) (ha : isotropic A (fun _ => 1)) (l : ℕ) (hl : l < 20) :
    energy (r-l) (FlagVar.residual A x l) ≤ (4*c)^l * eta A x := by
  induction l with
  | zero =>
    simp only [Nat.sub_zero,pow_zero,one_mul,eta]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (M_nn _ _))
  | succ l ih =>
    have hr := h.hr
    have hm := h.hm
    have hc := h.hc
    have hc' := zero_le_one.trans hc
    have he := eta_nn A x
    have h₁ : energy (r-(l+1)) (FlagVar.down x (FlagVar.residual A x l)) ≤
        c * ((4*c)^l * eta A x) :=
      (h.down _ (by omega) _).trans (mul_le_mul_of_nonneg_left (ih (by omega)) hc')
    let n := Fintype.card ι
    have hs := shift_sq n (r-(l+1)) (by unfold n; omega) x
    have h₂ : shift n (r-(l+1)) x ^2 * energy (r-(l+1)) (FlagVar.level A x (l+1)) ≤
        c * ((4*c)^l * eta A x) := by
      calc
        _ ≤ err n x ^2 * (c^(l+1) * M A 0) :=
          mul_le_mul hs (h.level A ha _ (by omega)) (energy_nn _ _) (sq_nonneg _)
        _ = c * (c^l * (err n x ^2 * M A 0)) := by ring
        _ ≤ _ := by
          have hη : err n x ^2 * M A 0 ≤ eta A x := le_add_of_nonneg_left (energy_nn _ _)
          have hm0 := M_nn A 0
          exact mul_le_mul_of_nonneg_left (mul_le_mul
            (pow_le_pow_left₀ hc' (by linarith : c ≤ 4*c) l) hη
            (by positivity) (by positivity)) hc'
    rw [energy_eq _ _ _ (residual_succ A ha x l (by omega))]
    refine (energy_dist _ _ _ _).trans ?_
    rw [mul_assoc 2 (shift _ _ x ^2),pow_succ' (4*c)]
    unfold n at h₂
    linarith only [h₁,h₂]

theorem Control.drift (h : Control (Fintype.card ι) r x c)
    (A : Frame ι r) (ha : isotropic A (fun _ => 1)) (l k : ℕ) (hl : l+k ≤ 20) :
    energy (r-l) (FlagVar.drift A x l k) ≤ (4*c)^(l+2*k) * eta A x := by
  have hc := h.hc
  have hc' := zero_le_one.trans hc
  have he := eta_nn A x
  induction k generalizing l with
  | zero =>
    have hz : energy (r-l) (FlagVar.drift A x l 0) = 0 := by simp [FlagVar.drift,energy]
    rw [hz]
    positivity
  | succ k ih =>
    have h₁ := (h.up l (by omega) (FlagVar.drift A x (l+1) k)).trans
      (mul_le_mul_of_nonneg_left (ih (l+1) (by omega)) hc')
    have h₂ := (h.residual A ha l (by omega)).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith : 1 ≤ 4*c) (show l ≤ l+1+2*k by omega)) he)
    rw [drift_succ,show l+2*(k+1) = l+1+2*k+1 by omega,pow_succ']
    refine (energy_sum _ _ _).trans ?_
    have hx := mul_le_mul_of_nonneg_right hc
      (show 0 ≤ (4*c)^(l+1+2*k) * eta A x by positivity)
    linarith only [h₁,h₂,hx]

#print axioms Control.drift
end RA18.Volume.FlagVar

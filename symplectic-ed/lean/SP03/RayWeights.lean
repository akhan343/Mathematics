module
public import SP03.RayLevelCount
public import SP03.ValueSlope

/-! The pole order of each shifted value at infinity from the first two coefficients. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Ray
open Matrix Gauge.Plane.Pole

open HahnSeries
variable {m : ℕ} {D : ComplexMat m}

theorem twisted_fix (a : AlgebraicIndependent ℚ (flat D)) (x : Branches D) :
    turn (scaledValue x)=scaledValue x := by
  have k : turn.mapMatrix x.val=x.val := by
    ext i j q
    change (turn (x.val i j)).coeff q=_
    rw [turn_coeff]
    by_cases e : (x.val i j).coeff q=0
    · rw [e,mul_zero]
    obtain ⟨n,w⟩ := all_unramified a x.property i j q e
    rw [Nat.cast_one,one_mul] at w
    rw [(phase_one_iff _).mpr ⟨n,w⟩,one_mul]
  have e (V Z : Mat m F) :
      turn (value V Z)=value (turn.mapMatrix V) (turn.mapMatrix Z) := by
    simp [value,pairing,trace,Matrix.mul_apply]
  rw [scaledValue,price_scale,map_mul,e,turn_input,k,map_pow,turn_s]

theorem integral_power (a : AlgebraicIndependent ℚ (flat D)) (x : Branches D)
    (q : ℚ) (n : (scaledValue x).coeff q≠0) : ∃ i : ℕ, q=(i:ℚ) := by
  have f := turn_coeff (scaledValue x) q
  rw [twisted_fix a] at f
  obtain ⟨j,w⟩ := (phase_one_iff _).mp (mul_right_cancel₀ n (f.symm.trans (one_mul _).symm))
  obtain ⟨u,r,_⟩ := integral_price a x
  have t : 0≤q := le_of_not_gt (fun e => n ((congrArg (fun z : F => z.coeff q)
    (show u.val=scaledValue x from r)).symm.trans (nonneg u.property q e)))
  rw [w] at t
  exact ⟨j.toNat,w.trans (by exact_mod_cast (Int.toNat_of_nonneg (by exact_mod_cast t)).symm)⟩

open Classical in
def lost (h : ℂ) (x : Branches D) : ℕ :=
  if value D (limit x.val) = h then
    if (scaledValue x).coeff 1=0 then 2 else 1
  else 0

theorem lost_le (h : ℂ) (x : Branches D) : lost h x≤2 := by
  unfold lost; split_ifs <;> decide

theorem shifted_low (a : AlgebraicIndependent ℚ (flat D)) (x : Branches D) (h : ℂ)
    {q : ℚ} (e : q < lost h x) :
    (C h-scaledValue x).coeff q=0 := by
  rw [coeff_sub]
  by_cases y : q=0
  · subst q
    rw [price_zero a]
    unfold lost at e
    split_ifs at e with f <;> simp_all [C]
  have b : (C h : F).coeff q = 0 := coeff_single_of_ne y
  rw [b,zero_sub,neg_eq_zero]
  by_contra n
  obtain ⟨i,rfl⟩ := integral_power a x q n
  have k : i < lost h x := by exact_mod_cast e
  have z : i ≠ 0 := by exact_mod_cast y
  have w : i=1 := by have := lost_le h x; omega
  subst i
  rw [Nat.cast_one] at n
  unfold lost at k
  split_ifs at k <;> omega

theorem lost_contact (a : AlgebraicIndependent ℚ (flat D)) (x : Branches D) (h : ℂ)
    (u : lost h x<2) : (C h-scaledValue x).coeff (lost h x)≠0 := by
  unfold lost at u ⊢
  split_ifs at * with r w
  · omega
  · simpa [C] using w
  rw [Nat.cast_zero,coeff_sub,price_zero a]
  simpa [C,sub_eq_zero] using Ne.symm r


theorem lower_power (x : F) (n : ℕ) (r : ℚ) :
    (x / parameter^n).coeff r = x.coeff (r+n) := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    have l : x / parameter^(n+1) * parameter = x / parameter^n := by
      rw [pow_succ,← div_div,div_mul_cancel₀ _ nonzero]
    have g := congrArg (fun z : F => z.coeff (r+1)) l
    rw [mul_comm] at g
    conv at g => lhs; arg 1; lhs; unfold parameter
    rw [coeff_single_mul,add_sub_cancel_right,one_mul,ih] at g
    rw [g,Nat.cast_succ]
    congr 1
    ring

def time : integral :=
  ⟨parameter,order_laws.monotone (zero_le_one : (0:ℤ)≤1) p_mem⟩

theorem reduce_time : reduction time=0 := by
  change (single (1:ℚ) (1:ℂ)).coeff 0=0
  simp

theorem weight_lift (a : AlgebraicIndependent ℚ (flat D)) (x : Branches D) (h : ℂ) :
    ∃ u : integral, u.val=(C h-scaledValue x)/parameter^(lost h x) ∧
      (lost h x<2 → reduction u≠0) := by
  have e : (C h-scaledValue x)/parameter^(lost h x)∈integral := by
    apply (band_iff (k:=0)).mpr
    intro r v
    rw [lower_power]
    apply shifted_low a
    rw [Int.cast_zero] at v
    linarith
  refine ⟨⟨_,e⟩,rfl,fun k => ?_⟩
  change ((C h-scaledValue x)/parameter^(lost h x)).coeff 0≠0
  rw [lower_power,zero_add]
  exact lost_contact a x h k

end SP03.Series.Ray
end

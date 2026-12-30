import KE01.PackedInput
import KE01.PackedTrial

/-! # Entry and spectral bounds for the small system on every draw -/
noncomputable section
open Matrix Finset
namespace KE01.Quadratic
open Power Stack Radix TracePower
variable {n r L : ℕ} {u : ℝ}

theorem shift_upper (p : Early.Params n) :
    Packing.shift p ≤ bound (6+4*p.L) := by
  have hk := Packing.hk p
  have hn : (n:ℝ) ≤ 2^p.L := by exact_mod_cast p.dim
  have hs : Packing.s p ≤ (n:ℝ)^2 := div_le_self (by positivity)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))
  calc
    _ ≤ 64*((2:ℝ)^p.L)^2*((2:ℝ)^p.L)^2 := by
      unfold Packing.shift
      have h := Packing.scale_pos p
      have h0 : 0 ≤ p.κ := zero_le_one.trans p.d.bound
      have hs' := hs.trans (pow_le_pow_left₀ (by positivity) hn 2)
      gcongr
    _ = bound (6+4*p.L) := by rw [bound,pow_add,Nat.mul_comm 4 p.L,pow_mul]; ring

theorem add_entries {A B : Mat r} {a : ℕ} (ha : Entry A a) (hb : Entry B a) :
    Entry (A+B) (a+1) := by
  intro i j
  rw [Matrix.add_apply,bound,pow_succ,mul_two]
  exact (abs_add_le _ _).trans (add_le_add (ha i j) (hb i j))

theorem gram_entries {Y : Rect n r} (hy : Entry Y (50*L^2)) (hn : n ≤ 2^L) :
    Entry (Yᵀ * Y) (L+(50*L^2+50*L^2)) :=
  Entry.mul (A:=Yᵀ) (fun i j => hy j i) hy hn

theorem core_entries {C : Mat n} {R : Rect n r} (hL : 1 ≤ L) (hn : n ≤ 2^L)
    (hu : 0 < u) (hi : u⁻¹ ≤ bound (2*L)) (hu' : u ≤ bound (6+4*L))
    (hC : ∀ i j, |C i j| ≤ 1) (hR : Entry R (4*L)) :
    Entry (PowerApply.small C (PowerApply.filter C R u L) u) (100000*L^2) := by
  have ht : Entry C 0 := by simpa [Entry,bound] using hC
  have hw : Entry Cᵀ 0 := fun i j => ht j i
  have hs : |(16*u)⁻¹| ≤ bound (2*L) := by
    rw [abs_of_pos (by positivity)]
    exact (one_div_le_one_div_of_le hu (show u ≤ 16*u by linarith) |>.trans
      (by simpa [one_div] using hi)) |>.trans' (by simp)
  have hl : L ≤ L^2 := Nat.le_self_pow (by decide) _
  have hf : Entry (PowerApply.filter C R u L) (50*L^2) :=
    (((ht.mul hw hn).smul hs).power hR hn (10*L)).mono (by linarith)
  have hId : Entry (1 : Mat r) (L+(50*L^2+50*L^2)) := by
    intro i j
    rw [Matrix.one_apply]
    split
    · simpa only [abs_one] using bound_one (L+(50*L^2+50*L^2))
    · simpa using (bound_pos (L+(50*L^2+50*L^2))).le
  have hg := add_entries (gram_entries hf hn) hId
  have hh := hg.smul (s:=u) (by rwa [abs_of_pos hu] : |u| ≤ bound (6+4*L))
  have hy := gram_entries (Y_bound hL hn hu hi hC hR) hn
  rw [PowerApply.small,Switch.primal,one_smul]
  exact (add_entries hh (hy.mono (by omega))).mono (by omega)

theorem core_low {C : Mat n} {F : Rect n r} (_hL : 1 ≤ L) (hu : 0 < u)
    (hi : u⁻¹ ≤ bound (2*L)) (x : Vec r) :
    (bound (100000*L^2))⁻¹ * len2 x ≤ x ⬝ᵥ (PowerApply.small C F u *ᵥ x) := by
  have hl : L ≤ L^2 := Nat.le_self_pow (by decide) _
  have h : u⁻¹ ≤ bound (100000*L^2) :=
    hi.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega))
  have ht := one_div_le_one_div_of_le (inv_pos.mpr hu) h
  simp only [one_div,inv_inv] at ht
  exact (mul_le_mul_of_nonneg_right ht (len2_nonneg x)).trans (small_lower C F hu x)

end KE01.Quadratic

module
public import RA18.FlatCore
public import RA18.Thin
public import RA18.FlatRepeat
@[expose] public section
/-! The worst normalized squared bound for all real isometries is
unchanged by restricting to equal row lengths. -/
open Matrix Finset Filter Topology
noncomputable section
namespace RA18.Uniform
variable {r n : ℕ} {C : ℝ}

theorem uniform_iff (hc : 1 ≤ C) : Bound C ↔ Flat C := by
  refine ⟨fun h m k hk hm U ho _ => h m k hk hm U ho, fun h => by_rational ?_⟩
  intro n r hr hn U ho hq
  apply at_limit
  intro d hd
  obtain ⟨V,hv,hqr,hl,_,pull⟩ := thin hr hn U ho hq d (by omega)
  have hdn := hn.trans_le (Nat.le_mul_of_pos_left n (show 0 < d by omega))
  have hh (m k : ℕ) (hk : 0 < k) (hm : k < m) (Y : Frame (Fin m) k)
      (hy : ortho Y) (hyq : RationalDiag Y) (b : ℝ) (hb : 0 < b)
      (hl : ∀ i, b ≤ (Y * Yᵀ) i i) : Wins Y (C*k/b) :=
    flatten hk hm Y hy hyq b hb hl C (zero_lt_one.trans_le hc)
      (fun l hl => h l k hk hl)
  have hwin := by_flatten hc hh hdn hr V hv hqr d hd hl
  have hd' : 1 < (d:ℝ) := by exact_mod_cast hd
  have hp := sub_pos.mpr (show 1/(d:ℝ) < 1 by rw [one_div]; exact inv_lt_one_of_one_lt₀ hd')
  have hc' := zero_lt_one.trans_le hc
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hr.trans hn
  have hd0 : 0 < (d:ℝ) := by linarith
  have w : Wins U ((C*((d*n:ℕ):ℝ)/(1-1/(d:ℝ)))/d) :=
    pull _ (by push_cast; positivity) hwin
  rw [Nat.cast_mul,div_right_comm,← mul_assoc,mul_right_comm,mul_div_cancel_right₀ _ hd0.ne'] at w
  exact w

theorem conjecture_iff : Conjecture ↔ Flat 1 :=
  all_iff.trans (uniform_iff le_rfl)

/-- Asymptotic control at every fixed even difference between corank and
rank, on equal-row-length matrices only. -/
def NearHalf (C : ℝ) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, r < m →
    ∀ V : Frame (Fin (2*m)) (m-r), ortho V →
    (∀ i, (V * Vᵀ) i i = ((m-r:ℕ):ℝ)/((2*m:ℕ):ℝ)) →
    Wins V ((C+ε)*((2*m:ℕ):ℝ))

lemma rational_flat {U : Frame (Fin n) r} (h : ∀ i, (U * Uᵀ) i i = (r:ℝ)/n) :
    RationalDiag U :=
  fun i => ⟨(r:ℚ)/n,by simp [h]⟩

#print axioms uniform_iff
#print axioms conjecture_iff

lemma from_pair (hc : 1 ≤ C) (hr : 0 < r) (hn : r < n)
    (h : ∀ V : Frame (Fin (2*n)) (n-r), ortho V →
      (∀ i, (V * Vᵀ) i i = ((n-r:ℕ):ℝ)/((2*n:ℕ):ℝ)) → Wins V (C*((2*n:ℕ):ℝ)))
    (U : Frame (Fin n) r) (hu : ortho U) (he : ∀ i, (U * Uᵀ) i i = (r:ℝ)/n) :
    Wins U (C*n) := by
  obtain ⟨W,hw,hw',ho⟩ := other U hu hn.le
  have hp : 1 < (n:ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hne : (n:ℝ) ≠ 0 := by linarith
  have hei (i) : (W * Wᵀ) i i = ((n-r:ℕ):ℝ)/n := by
    rw [hw',Matrix.sub_apply,Matrix.one_apply_eq,he,Nat.cast_sub hn.le,sub_div,div_self hne]
  obtain ⟨V,hv,_,_,hf,pull⟩ := thin (by omega) (by omega) W hw (rational_flat hei)
    2 (by decide)
  have hgt : 1 < C*n := hp.trans_le (le_mul_of_one_le_left (by positivity) hc)
  apply swap hu hw ho (by omega) hgt
  have hcn : 0 < C*((2*n:ℕ):ℝ) := by
    have := zero_lt_one.trans_le hc
    push_cast
    positivity
  have hh : Wins W (C*((2*n:ℕ):ℝ)/(2:ℕ)) := pull _ hcn (h V hv (hf hei))
  rw [show C*((2*n:ℕ):ℝ)/(2:ℕ) = C*n by push_cast; ring] at hh
  exact hh

theorem half_to_flat (hc : 1 ≤ C) (h : NearHalf C) : Flat C := by
  intro n r hr hn U hu he
  have hε (a : ℝ) (ha : 0 < a) : Wins U ((C+a)*n) := by
    obtain ⟨M,hM⟩ := eventually_atTop.1 (h r hr a ha)
    let d := M+1
    have hd : 0 < d := Nat.succ_pos _
    have dn := Nat.le_mul_of_pos_left n hd
    have hm := Nat.le_mul_of_pos_right d (hr.trans hn)
    obtain ⟨V,hv,_,_,hf,pull⟩ := thin hr hn U hu (rational_flat he) d hd
    have hs := hn.trans_le dn
    have hb := from_pair (by linarith : 1 ≤ C+a) hr hs
      (hM (d*n) ((Nat.le_succ M).trans hm) hs) V hv (hf he)
    have hp : 0 < (C+a)*((d*n:ℕ):ℝ) := by
      have : 0 < C+a := by linarith
      have := hr.trans hn
      positivity
    have hh : Wins U ((C+a)*((d*n:ℕ):ℝ)/d) := pull _ hp hb
    rw [Nat.cast_mul,← mul_assoc,mul_right_comm,mul_div_cancel_right₀ _ (by positivity)] at hh
    exact hh
  have ht : Tendsto (fun a : ℝ => (C+a)*n) (𝓝[>] 0) (𝓝 (C*n)) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun a : ℝ => (C+a)*n) by fun_prop).continuousWithinAt
      (s := Set.Ioi (0:ℝ)) (x := 0)
  exact (closed (U := U)).mem_of_tendsto ht
    (mem_of_superset self_mem_nhdsWithin (fun a ha => hε a ha))

#print axioms half_to_flat


theorem half_iff (hc : 1 ≤ C) : Bound C ↔ NearHalf C := by
  refine ⟨?_,fun h => (uniform_iff hc).mpr (half_to_flat hc h)⟩
  intro h r hr ε hε
  filter_upwards with n hn V hv _
  exact (h _ _ (by omega) (by omega) V hv).mono
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le) (by positivity))

theorem conjecture_half : Conjecture ↔ NearHalf 1 :=
  all_iff.trans (half_iff le_rfl)

#print axioms half_iff
#print axioms conjecture_half

end RA18.Uniform

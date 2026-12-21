module
public import SP03.FlowFreeOrbitClass

/-! Dyadic scalar separation for the free orbit representatives. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.FlowPole
open Triple.FourSplit.FlowFreeOrbit Function
set_option maxHeartbeats 2200000
variable {x y : ℂ} {n : ℕ}

theorem abs_close (h : ‖x-y‖ ≤ (1:ℝ)/2^43) :
    |(|x.re| - |y.re|)| ≤ (1:ℝ)/2^43 :=
  (abs_abs_sub_abs_le_abs_sub x.re y.re).trans ((Complex.abs_re_le_norm (x-y)).trans h)

theorem entry_ne (h : ‖x-y‖ ≤ (1:ℝ)/2^43) (k : (1:ℝ)/2^22 ≤ |y.re|) : x≠0 := by
  rintro rfl
  have z := abs_close h
  simp at z
  linarith

theorem rounded (h : ‖x-y‖ ≤ (1:ℝ)/2^43) {r : ℕ}
    (e : |2^18 * |y.re| - (r:ℝ)| ≤ 1/2 - 1/2^23) :
    |2^18 * |x.re| - (r:ℝ)| < 1/2 := by
  obtain ⟨a,b⟩ := abs_le.mp (abs_close h)
  obtain ⟨c,d⟩ := abs_le.mp e
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem round_unique {a : ℝ} {r t : ℕ} (v : |a - (r:ℝ)| < 1/2) (w : |a - (t:ℝ)| < 1/2) :
    r=t := by
  have lt {i j : ℕ} (a' : |a - (i:ℝ)| < 1/2) (b' : |a - (j:ℝ)| < 1/2) : i ≤ j := by
    by_contra! p
    have l : (j:ℝ)+1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt p
    linarith [(abs_lt.mp a').1,(abs_lt.mp b').2]
  exact le_antisymm (lt v w) (lt w v)

theorem separated_centers (X c : Fin n → ComplexMat 4) (r : Fin n × Bool → ℕ)
    (h : ∀ k i j, ‖X k i j - c k i j‖ ≤ (1:ℝ) / 2^43) (v : Injective r)
    (a : ∀ k (j : Fin 3), (1:ℝ)/2^22 ≤ |(c k (.inl 0) (.inl j.succ)).re|)
    (b : ∀ k, (1:ℝ)/2^22 ≤ |(c k (.inl 0) (.inr 3)).re|)
    (e : ∀ p : Fin n × Bool, |2^18 * |(spot (c p.1) p.2).re| - (r p : ℝ)| ≤ 1/2 - 1/2^23) :
    (∀ k (j : Fin 3), X k (.inl 0) (.inl j.succ) ≠ 0) ∧
    (∀ k, X k (.inl 0) (.inr 3) ≠ 0) ∧
    Injective (fun p : Fin n × Bool => (spot (X p.1) p.2)^2) := by
  have d (p : Fin n × Bool) : ‖spot (X p.1) p.2 - spot (c p.1) p.2‖ ≤ (1:ℝ)/2^43 := by
    obtain ⟨k,s⟩ := p
    cases s <;> exact h k _ _
  refine ⟨fun k j => entry_ne (h k _ _) (a k j),fun k => entry_ne (h k _ _) (b k),?_⟩
  intro p q u
  have t : |(spot (X p.1) p.2).re| = |(spot (X q.1) q.2).re| := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp u with w|w <;> simp [w]
  apply v
  have l := rounded (d p) (e p)
  rw [t] at l
  exact round_unique l (rounded (d q) (e q))

def amplitude (x : ℕ) := x - 2^154 + (2^154 - x)
def nonzeroOK (x : ℕ) := decide (2^122 ≤ amplitude x)
def roundOK (x r : ℕ) :=
  decide (amplitude x + 2^103 ≤ r*2^126 + 2^125 ∧ r*2^126 + 2^103 ≤ amplitude x + 2^125)

theorem amplitude_eq (x : ℕ) :
    |((x:ℝ)-2^154)/2^144| = (amplitude x : ℝ)/2^144 := by
  rw [abs_div,abs_of_pos (show (0:ℝ)<2^144 by positivity)]
  congr 1
  rcases le_total x (2^154) with h|h
  · rw [amplitude,Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h]
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h)) |>.trans (neg_sub _ _)
  rw [amplitude,Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact abs_of_nonneg (sub_nonneg.mpr (show (2:ℝ)^154 ≤ x by exact_mod_cast h))

theorem nonzero_ok {x : ℕ} (h : nonzeroOK x=true) :
    (1:ℝ)/2^22 ≤ |((x:ℝ)-2^154)/2^144| := by
  have a : 2^122 ≤ amplitude x := of_decide_eq_true h
  have e : (2:ℝ)^122 ≤ amplitude x := by exact_mod_cast a
  rw [amplitude_eq]
  linarith

theorem round_ok {x r : ℕ} (h : roundOK x r=true) :
    |2^18 * |((x:ℝ)-2^154)/2^144| - (r:ℝ)| ≤ 1/2 - 1/2^23 := by
  have u : amplitude x + 2^103 ≤ r*2^126 + 2^125 ∧ r*2^126 + 2^103 ≤ amplitude x + 2^125 :=
    of_decide_eq_true h
  have a : (amplitude x:ℝ) + 2^103 ≤ (r:ℝ)*2^126 + 2^125 := by exact_mod_cast u.1
  have b : (r:ℝ)*2^126 + 2^103 ≤ (amplitude x:ℝ) + 2^125 := by exact_mod_cast u.2
  rw [amplitude_eq]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end SP03.Series.DiagPhase.FlowPole
end

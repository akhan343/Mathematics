module
public import RA18.RecTwoFourier
public import RA18.RecTwoTable
@[expose] public section

/-! Transfer factors, interval packing and the depth bounds for ternary phases.
The finite angular subdivision itself is external to Lean. -/
noncomputable section
namespace RA18.RecTwo
set_option maxHeartbeats 1200000

lemma phi_ge_one {h K : ℝ} (hh : 1 < h) (hk : 1 ≤ K) :
    1 ≤ phi h K := by
  have h₀ : 0 < h := by linarith
  have k₀ : 0 < K := by linarith
  have k₁ : 0 ≤ K-1 := by linarith
  unfold phi
  exact le_add_of_nonneg_right (by positivity)

lemma phi_mono {H h K : ℝ} (hH : 1 < H) (hh : H ≤ h) (hk : 1 ≤ K) :
    phi H K ≤ phi h K := by
  have h₀ : 0 < H := by linarith
  have h₁ : 0 < H-1 := by linarith
  have h₂ : 0 < h := by linarith
  have h₃ : 0 < h-1 := by linarith
  have k₀ : 0 < K := by linarith
  have k₁ : 0 ≤ K-1 := by linarith
  let f (x : ℝ) := 1 + 2*K/(x-1)
  let u (x : ℝ) := (1 + K/x) / f x
  have dec : f h ≤ f H := by
    unfold f
    gcongr
  have eq (x : ℝ) (hx : 1 < x) : u x = 1 - K*(1+1/x)/(x-1+2*K) := by
    have xp : 0 < x := by linarith
    have xm : 0 < x-1 := by linarith
    unfold u f
    field_simp
    ring
  have inc : u H ≤ u h := by
    rw [eq _ hH,eq _ (hH.trans_le hh)]
    gcongr
  have rep (x : ℝ) (hx : 1 < x) : phi x K = 1 + (K-1)*u x / f x := by
    rw [phi_expand hx hk]
    unfold u f
    rw [pow_two (1+2*K/(x-1)),← div_div,← mul_div_assoc]
  have pu : 0 ≤ u H := by unfold u f; positivity
  have pf : 0 < f h := by unfold f; positivity
  rw [rep _ hH,rep _ (hH.trans_le hh)]
  gcongr

def regime (H G M : ℝ) : Prop :=
  (H=80 ∧ G=31/10 ∧ M=18/5) ∨
  (H=286 ∧ G=293/100 ∧ M=303/100) ∨
  (H=720 ∧ G=73/25 ∧ M=297/100) ∨
  (H=6000 ∧ G=291/100 ∧ M=73/25)

lemma regime.bounds {H G M : ℝ} (hr : regime H G M) :
    1 < H ∧ 1 ≤ M ∧ M^2 < H ∧ (1-2*(1/(1+H)))^2 > (G-1)/G ∧
      (1-2*(1/(1+H/M^2)))^2 > 1/2 := by
  rcases hr with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> norm_num

lemma regime.product {H G M h K : ℝ} (hr : regime H G M) (hh : H ≤ h)
    (hk : 1 ≤ K) (hK : K ≤ M) : G ≤ phi h K * phi (h/K^2) (M/K) := by
  obtain ⟨hH,hM,hm,_⟩ := hr.bounds
  have ht : G ≤ phi H K * phi (H/K^2) (M/K) := by
    rcases hr with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact product_80 K hk hK
    · exact product_286 K hk hK
    · exact product_720 K hk hK
    · exact product_6000 K hk hK
  have k₀ : 0 < K := by linarith
  have hs : 1 < H/K^2 := (one_lt_div (by positivity)).mpr (by nlinarith)
  have ht' : 1 ≤ M/K := (one_le_div k₀).mpr hK
  exact ht.trans (mul_le_mul (phi_mono hH hh hk)
    (phi_mono hs (div_le_div_of_nonneg_right hh (sq_nonneg K)) ht')
    (zero_le_one.trans (phi_ge_one hs ht'))
    (zero_le_one.trans (phi_ge_one (hH.trans_le hh) hk)))

/-- The cost product condition suffices. The choice of a splitting point
is made inside the kernel by the intermediate value theorem. -/
theorem split_factor {H G M h c c' : ℝ} (hr : regime H G M) (hh : H ≤ h)
    (hc : 1 ≤ c) (hc' : 1 ≤ c') (hcc : c*c' ≤ G) :
    ∃ K ∈ Set.Icc 1 M, c = phi h K ∧ c' ≤ phi (h/K^2) (M/K) := by
  obtain ⟨hH,hM,_,_⟩ := hr.bounds
  have h0 : 0 < h := by linarith
  have hm : 0 < h-1 := by linarith
  have m₀ : 0 < M := by linarith
  have he : G ≤ phi h M := by
    simpa [phi,m₀.ne'] using hr.product hh hM (le_refl M)
  have cont : ContinuousOn (phi h) (Set.Icc 1 M) := by
    intro x hx
    have x₀ : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
    have hd : h*(h-1+2*x)^2 ≠ 0 := by positivity
    exact (show ContinuousAt (phi h) x from by unfold phi; fun_prop).continuousWithinAt
  have hmem : c ∈ Set.Icc (phi h 1) (phi h M) :=
    ⟨by simpa [phi] using hc, (le_mul_of_one_le_right (zero_le_one.trans hc) hc').trans
      (hcc.trans he)⟩
  obtain ⟨k,hk,hk'⟩ := intermediate_value_Icc hM cont hmem
  refine ⟨k,hk,hk'.symm,?_⟩
  have hb := hcc.trans (hr.product hh hk.1 hk.2)
  rw [hk'] at hb
  exact le_of_mul_le_mul_left hb (lt_of_lt_of_le zero_lt_one hc)

/-- An arc misses a width threshold when it lies strictly in this interval. -/
def missed (α T x : ℝ) : Prop := T < x ∧ x < 180+α-T

theorem two_arcs {α T U p q d : ℝ} (ha : α < 180-T) (hd : d ≤ |p-q|)
    (hs : d+2*T+U ≥ 360) : ¬(missed α T p ∧ missed α U q) := by
  rintro ⟨⟨p1,p2⟩,⟨q1,q2⟩⟩
  rcases le_total p q with h | h
  · rw [abs_of_nonpos (by linarith : p-q ≤ 0)] at hd
    linarith
  · rw [abs_of_nonneg (by linarith : 0 ≤ p-q)] at hd
    linarith

theorem three_arcs {α T U V p q r d e f : ℝ} (ha : α < 180-T)
    (hT : V ≤ T) (hU : V ≤ U)
    (hd : d ≤ |p-q|) (he : e ≤ |q-r|) (hf : f ≤ |r-p|)
    (ha1 : d+e+T+2*V ≥ 360) (ha2 : e+f+T+2*V ≥ 360) (ha3 : f+d+T+2*V ≥ 360) :
    ¬(missed α T p ∧ missed α U q ∧ missed α V r) := by
  rintro ⟨⟨p1,p2⟩,⟨q1,q2⟩,⟨r1,r2⟩⟩
  rw [abs_eq_max_neg] at hd he hf
  simp only [le_max_iff] at hd he hf
  rcases hd with a|a <;> rcases he with b|b <;> rcases hf with c|c <;> linarith

def odds : ℕ → ℝ
  | 0 => 6
  | 1 => 31
  | 2 => 80
  | 3 => 286
  | k+4 => 12*(73/25)^(k+4)

theorem depth_step (k : ℕ) :
    ∃ H G M, regime H G M ∧ H ≤ odds (k+2) ∧ odds k * M^2 ≤ odds (k+2) := by
  rcases k with _|_|_|_|k
  · exact ⟨80,31/10,18/5,Or.inl ⟨rfl,rfl,rfl⟩,by norm_num [odds]⟩
  · exact ⟨286,293/100,303/100,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩),by norm_num [odds]⟩
  · exact ⟨720,73/25,297/100,Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)),by norm_num [odds]⟩
  · exact ⟨720,73/25,297/100,Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)),by norm_num [odds]⟩
  · refine ⟨6000,291/100,73/25,Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)),?_,?_⟩
    · rw [show k+4+2=k+2+4 by omega,odds,show k+2+4=k+6 by omega,pow_add]
      have := one_le_pow₀ (show (1:ℝ) ≤ 73/25 by norm_num) (n := k)
      linarith
    · rw [show k+4+2=k+2+4 by omega,odds,odds,show k+2+4=k+4+2 by omega,pow_add _ (k+4) 2]
      exact le_of_eq (mul_assoc _ _ _)

theorem odds_le (k : ℕ) : odds k ≤ 12*(73/25)^k := by
  rcases k with _|_|_|_|k <;> norm_num [odds]

theorem eventual_depth {k : ℕ} (hk : 41 ≤ k) :
    1 + odds k < 4*3^k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
  have h₀ := one_le_pow₀ (show (1:ℝ) ≤ 3 by norm_num) (n := n)
  have h₁ := pow_le_pow_left₀ (show (0:ℝ) ≤ 73/25 by norm_num)
    (show (73:ℝ)/25 ≤ 3 by norm_num) n
  have h₂ := odds_le (41+n)
  rw [pow_add] at h₂ ⊢
  have h₃ := pow_pos (by norm_num : (0:ℝ) < 3) n
  linarith

#print axioms split_factor
#print axioms three_arcs
#print axioms depth_step
#print axioms eventual_depth
end RA18.RecTwo

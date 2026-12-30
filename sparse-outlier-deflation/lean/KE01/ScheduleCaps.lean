import KE01.ScheduleTrial
import KE01.ScheduleMoments
import KE01.StackApplications

/-!
Size-test failures under the finite-history score bounds. Row and column
draws are allowed to depend on the preceding history. The constants here
use the probability window of Stack.probability_window, the multiplier
1000 L, and the additive floor 1/n¹⁰ before rounding.
-/

noncomputable section
open Matrix Finset KE01.Stack
namespace KE01.Schedule

variable {n N k B R L i : ℕ} {A Y : Mat n} {a : ℝ}
variable {Ω Λ : Type} [Fintype Ω] [Fintype Λ]

/-- Use ratio four for probe preparation at the terminal level. -/
def gamma (B R i : ℕ) : ℝ :=
  if i < depth B R then (rhoN B R (i+1):ℝ) / rhoN B R i else 4

def probeShift (a : ℝ) (B R i : ℕ) := gamma B R i * (a * rhoN B R i)

def multiplier (L B R i : ℕ) := 16 * (1000 * (L:ℝ)) * gamma B R i

def extra (n : ℕ) : ℝ := 4 * (1 / (n:ℝ)^10)

def envelope (L B i : ℕ) : ℝ := 16000 * (L:ℝ) * (B:ℝ)^(2*i+3)

def tolerance (L : ℕ) : ℝ := 1 / (10^8 * (L:ℝ)^6)

theorem gamma_bounds (hB : 4 ≤ B) (hR : 1 ≤ R) (i : ℕ) :
    1 ≤ gamma B R i ∧ gamma B R i ≤ (B:ℝ)^(2*i+1) := by
  have h4 : (4:ℝ) ≤ B := by exact_mod_cast hB
  unfold gamma
  split
  next hi =>
    have hp : 0 < (rhoN B R i:ℝ) := by exact_mod_cast rhoN_pos (by omega : 1 ≤ B) hR i
    rw [one_le_div hp, div_le_iff₀ hp]
    constructor
    · exact_mod_cast rhoN_mono (by omega : 1 ≤ B) R (Nat.le_succ i)
    · exact_mod_cast ratio_bound (by omega : 1 < B) hi
  next =>
    refine ⟨by norm_num, h4.trans ?_⟩
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ B by linarith)
      (show 1 ≤ 2*i+1 by omega)

theorem probeShift_next (hB : 1 < B) (hR : 1 ≤ R) (hi : i < depth B R) :
    probeShift a B R i = a * rhoN B R (i+1) := by
  have hp : 0 < (rhoN B R i:ℝ) := by exact_mod_cast rhoN_pos hB.le hR i
  rw [probeShift, gamma, ite_eq_left hi]
  field_simp

theorem rounded_dim (hk : 1 ≤ k) (hkn : k < n) (hn : n ≤ N) :
    rounded n N k ≤ 4*n := by
  have hh : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h := (rounded_spec hk hkn hn).2.le.trans (mul_le_mul_of_nonneg_left
    ((min_le_left _ _).trans (div_le_self (by positivity) hh)) (by norm_num))
  exact_mod_cast h

theorem gamma_dim (hB : 4 ≤ B) (hR : 1 ≤ R) (hr : R ≤ 4*n) (i : ℕ) :
    gamma B R i ≤ 4*n := by
  unfold gamma
  split
  · have hp : 1 ≤ (rhoN B R i:ℝ) := by
      exact_mod_cast (show 1 ≤ rhoN B R i from rhoN_pos (by omega) hR i)
    refine (div_le_self (by positivity) hp).trans ?_
    exact_mod_cast ((min_le_right (B^((i+1)^2)) R).trans hr)
  · exact_mod_cast (show 4 ≤ 4*n by omega)

theorem envelope_ge (hL : 1 ≤ L) (hB : 4 ≤ B) (i : ℕ) :
    16 ≤ envelope L B i := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hb : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  exact (show (16:ℝ) ≤ 16000*L by linarith).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb))

theorem envelope_rate (hB : 4 ≤ B) (hR : 1 ≤ R) {j : ℕ} (hj : j ≤ i+1) :
    multiplier L B R j ≤ envelope L B i := by
  have hb : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  unfold multiplier envelope
  rw [← mul_assoc (16:ℝ)]
  norm_num
  exact mul_le_mul_of_nonneg_left ((gamma_bounds hB hR j).2.trans
    (pow_le_pow_right₀ hb (by omega))) (by positivity)

theorem envelope_extra (hn : 1 ≤ n) (hL : 1 ≤ L) (hB : 4 ≤ B)
    (hR : 1 ≤ R) (hr : R ≤ 4*n) (i : ℕ) :
    extra n ≤ envelope L B i / rhoN B R i := by
  have hp : 0 < (rhoN B R i:ℝ) := by exact_mod_cast rhoN_pos (by omega : 1 ≤ B) hR i
  have hdim : (rhoN B R i:ℝ) ≤ 4*n := by
    exact_mod_cast ((min_le_right (B^(i^2)) R).trans hr)
  have hn' : (n:ℝ) ≤ (n:ℝ)^10 := by exact_mod_cast Nat.le_self_pow (by decide : 10 ≠ 0) n
  rw [extra, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) hp]
  exact (show (4:ℝ) * rhoN B R i ≤ 16*n by linarith).trans
    (mul_le_mul (envelope_ge hL hB i) hn' (by positivity) (by unfold envelope; positivity))

theorem probe_scale {b : ℝ} (ha : 0 < a) (hb : b ≤ 4*a)
    (hB : 4 ≤ B) (hR : 1 ≤ R) {j : ℕ} (hj : i ≤ j) :
    0 < probeShift a B R j ∧ b / probeShift a B R j ≤ 4 / rhoN B R i := by
  have hp : 0 < (rhoN B R i:ℝ) := by exact_mod_cast rhoN_pos (by omega : 1 ≤ B) hR i
  have hq : a * rhoN B R i ≤ probeShift a B R j :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (rhoN_mono (by omega) R hj)) ha.le).trans
      (le_mul_of_one_le_left (by positivity) (gamma_bounds hB hR j).1)
  have hv := lt_of_lt_of_le (show (0:ℝ) < a * rhoN B R i by positivity) hq
  refine ⟨hv, (div_le_div_iff₀ hv hp).mpr ?_⟩
  linarith only [mul_le_mul_of_nonneg_right hb hp.le,hq]

private theorem cap_algebra {x : ℝ} (hx : 0 ≤ x) (hL : 1 ≤ L) :
    65 * (envelope L B i ^ 2 * x) * (10^8 * (L:ℝ)^6) ≤
      (capScale L:ℝ) * ((B:ℝ)^(4*i+6) * x) := by
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hb : ((B:ℝ)^(2*i+3))^2 = (B:ℝ)^(4*i+6) := by
    rw [← pow_mul, show (2*i+3)*2 = 4*i+6 by ring]
  have hc : (capScale L:ℝ) = (10:ℝ)^30 * (L:ℝ)^10 := by norm_num [capScale]
  rw [envelope, mul_pow, hb, hc]
  calc
    _ = ((65:ℝ) * 16000^2 * 10^8 * L^8) * ((B:ℝ)^(4*i+6)*x) := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num)
        (pow_le_pow_right₀ hl (by decide)) (by positivity) (by positivity)) (by positivity)

/-- The implementable integer rejection event has mass at most the prescribed
per-event tolerance on any history with the joint moment bound. -/
theorem interior_markov (p : History Ω) (W : Ω → ℕ)
    (hL : 1 ≤ L) (hB : 4 ≤ B) (hR : 1 ≤ R) (hk : 1 ≤ k)
    (hm : p.avg (fun h => (W h:ℝ)) ≤
      65 * (envelope L B i ^ 2 * ((N:ℝ) / rhoN B R i + (k:ℝ)^2))) :
    (∑ h with capScale L * B^(4*i+6) * (N + rhoN B R i * k^2) < W h * rhoN B R i,
      p.mass h) ≤ tolerance L := by
  let x := (N:ℝ) / rhoN B R i + (k:ℝ)^2
  let lim := (capScale L:ℝ) * ((B:ℝ)^(4*i+6) * x)
  have hp : 0 < lim := by
    have hc := capScale_pos hL
    unfold lim x
    positivity
  have he (h : Ω) : capScale L * B^(4*i+6) * (N + rhoN B R i * k^2) < W h * rhoN B R i ↔
      lim < (W h:ℝ) := by
    rw [← not_le, ← not_le]
    unfold lim x
    rw [rhoN_cast, ← Real.rpow_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_ofNat]
    exact not_congr (interior_iff (w:=fun _ => W h) (by omega : 1 ≤ B) hR)
  simp_rw [he]
  refine (p.cap hp (fun h => Nat.cast_nonneg (W h))).trans ?_
  rw [tolerance, div_le_div_iff₀ hp (by positivity), one_mul]
  exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans (cap_algebra (by positivity) hL)


private theorem two_models (hd : 0 < R) (hN : n ≤ k*R ∨ nnz A ≤ k*R^2)
    (hy : Y = A ∨ Y = endpoint A R k) :
    ∃ U V E F : Mat n, A = U + E ∧ Y = V + F ∧ U.rank + V.rank ≤ 3*k ∧
      SqBound E (4*sv A k^2) ∧ SqBound F (4*sv A k^2) := by
  obtain ⟨U,E,hA,hr,he⟩ := truncate_svd A k
  have he' : SqBound E (4*sv A k^2) := fun x => (he x).trans
    (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (sv A k)]) (len2_nonneg _))
  rcases hy with rfl|rfl
  · exact ⟨U,U,E,E,hA,hA,by omega,he',he'⟩
  · obtain ⟨V,F,hY,hv,hf,_⟩ := (endpoint_structure hd hN).2
    exact ⟨U,V,E,F,hA,hY,by omega,he',hf⟩

/-- A single interior cap failure, including support, row and column
counts. The random weight W may count the actual stored coordinates, which
need only be dominated by the masked input incidence count. -/
theorem interior_failure
    (hk : 1 ≤ k) (hkn : k < n) (hA : IsUnit A.det)
    (hL : 1 ≤ L) (hB : 4 ≤ B) (hR : R = rounded n (nnz A) k)
    (ha : 0 < a) (ht : sv A k ^ 2 ≤ a)
    (hY : Y = A ∨ Y = endpoint A R k)
    (p : History Ω) (q : Ω → History Λ) (live : Ω → Λ → Bool)
    (r s : Ω → Fin n → Bool) (c : Ω → Λ → Fin n → Bool)
    {w z : Ω → Vec n}
    (hw : ∀ i, p.avg (fun h => (w h i)^2) ≤ 1)
    (hz : ∀ i, p.avg (fun h => (z h i)^2) ≤ 1)
    (hr : ∀ l, p.avg (fun h => bit (r h l)) ≤
      multiplier L B R i * score A (probeShift a B R i) l + extra n)
    (hs : ∀ l, p.avg (fun h => bit (s h l)) ≤
      multiplier L B R (i+1) * score Y (probeShift a B R (i+1)) l + extra n)
    (hc : ∀ h l, (q h).avg (fun t => bit (c h t l)) ≤
      multiplier L B R i * score (paired A Y (w h) (z h))ᵀ (probeShift a B R i) l + extra n)
    (W : Ω × Λ → ℕ)
    (hW : ∀ h t, W (h,t) ≤ pairSize (source A) (r h) (s h) (c h t)) :
    (∑ h with capScale L * B^(4*i+6) * (nnz A + rhoN B R i * k^2) < W h * rhoN B R i,
      (p.extend q live).mass h) ≤ tolerance L := by
  have hN := Cubic.dim_le_nnz hA
  have h1 : 1 ≤ R := by rw [hR]; exact (rounded_gt_one hk hkn hN).le
  have hdim : R ≤ 4*n := by rw [hR]; exact rounded_dim hk hkn hN
  have hρ : 0 < (rhoN B R i:ℝ) := by exact_mod_cast rhoN_pos (by omega : 1 ≤ B) h1 i
  have hD : 1 ≤ envelope L B i := le_trans (by norm_num) (envelope_ge hL hB i)
  have hf := envelope_extra (by omega : 1 ≤ n) hL hB h1 hdim i
  have hb : 4 * sv A k ^ 2 ≤ 4*a := by linarith
  obtain ⟨hu,bu⟩ := probe_scale ha hb hB h1 (le_refl i)
  obtain ⟨hv,bv⟩ := probe_scale ha hb hB h1 (Nat.le_succ i)
  obtain ⟨U,V,E,F,hX,hZ,hrank,hE,hF⟩ :=
    two_models h1 (by rw [hR]; exact rounded_size hk) hY
  have hg := envelope_rate (L:=L) hB h1 (Nat.le_succ i)
  have hg' := envelope_rate (L:=L) hB h1 (le_refl (i+1))
  have hn : n ≤ (source A).card := by rw [source_card]; exact hN
  have hm := pair_moment (source A) p q r s c hX hZ hrank (by positivity) hE hF hw hz
    hu hu hv hD hρ hn hk bu bu bv
    (fun l => (hr l).trans (add_le_add
      (mul_le_mul_of_nonneg_right hg (score_nn A hu l)) hf))
    (fun l => (hs l).trans (add_le_add
      (mul_le_mul_of_nonneg_right hg' (score_nn Y hv l)) hf))
    (fun h l => (hc h l).trans (add_le_add
      (mul_le_mul_of_nonneg_right hg (score_nn _ hu l)) hf))
  rw [source_card] at hm
  apply interior_markov _ W hL hB h1 hk
  refine ((p.extend_le q live (fun h => (W h:ℝ)) (fun _ => by positivity)).trans ?_).trans hm
  exact p.mono fun h => (q h).mono fun t => Nat.cast_le.mpr (hW h t)

private theorem terminal_markov (p : History Ω) (W : Ω → ℕ)
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hm : p.avg (fun h => (W h:ℝ)) ≤ 5*(16*(1000*L)*4)*k + n*extra n) :
    (∑ h with capScale L * k < W h, p.mass h) ≤ tolerance L := by
  have ht : (n:ℝ) ≤ (n:ℝ)^10 := by exact_mod_cast Nat.le_self_pow (by decide : 10 ≠ 0) n
  have hf : (n:ℝ)*extra n ≤ 4 := by
    rw [extra, ← mul_assoc, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    linarith
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hμ : p.avg (fun h => (W h:ℝ)) ≤ 320004 * L * k := by
    linarith only [hm, hf, one_le_mul_of_one_le_of_one_le hl hk']
  have hp : (0:ℝ) < ↑(capScale L * k) := by
    have := capScale_pos hL
    positivity
  have hcap := p.cap hp (fun h => Nat.cast_nonneg (W h))
  simp only [Nat.cast_lt] at hcap
  refine hcap.trans ?_
  rw [tolerance, div_le_div_iff₀ hp (by positivity), one_mul, Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right hμ (by positivity)).trans ?_
  rw [show (capScale L:ℝ) = (10:ℝ)^30 * (L:ℝ)^10 by norm_num [capScale]]
  calc
    _ = (320004 * 10^8 * (L:ℝ)^7) * k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num)
      (pow_le_pow_right₀ hl (by decide)) (by positivity) (by positivity)) (by positivity)

/-- Separate terminal dimension caps, before dense inversion. The column
event is bounded on a joint history with arbitrary additional stopping. -/
theorem terminal_failures
    (hk : 1 ≤ k) (hkn : k < n) (hA : IsUnit A.det)
    (hL : 1 ≤ L) (hR : R = rounded n (nnz A) k)
    {u : ℝ} (hu : 0 < u) (ht : R * sv A k ^ 2 ≤ u)
    (p : History Ω) (q : Ω → History Λ) (live : Ω → Λ → Bool)
    (r : Ω → Fin n → Bool) (c : Ω → Λ → Fin n → Bool)
    {w : Ω → Vec n} (hw : ∀ i, p.avg (fun h => (w h i)^2) ≤ 1)
    (hr : ∀ l, p.avg (fun h => bit (r h l)) ≤
      16*(1000*L)*4 * score (endpoint A R k) u l + extra n)
    (hc : ∀ h l, (q h).avg (fun t => bit (c h t l)) ≤
      16*(1000*L)*4 * score (diagonal (w h) * endpoint A R k)ᵀ u l + extra n) :
    (∑ h with capScale L * k < selected (r h), p.mass h) ≤ tolerance L ∧
    (∑ h : Ω × Λ with capScale L * k < selected (c h.1 h.2), (p.extend q live).mass h)
      ≤ tolerance L := by
  have hd : 0 < R := by
    rw [hR]; exact lt_trans Nat.zero_lt_one (rounded_gt_one hk hkn (Cubic.dim_le_nnz hA))
  have hn : n ≤ k*R ∨ nnz A ≤ k*R^2 := by rw [hR]; exact rounded_size hk
  obtain ⟨h₁,h₂⟩ := final_counts (A:=A) (a:=16*(1000*(L:ℝ))*4) (f:=extra n)
    hd hn p q r c hu ht (by positivity) (by unfold extra; positivity) hw hr hc
  refine ⟨terminal_markov p (fun h => selected (r h)) (by omega : 1 ≤ n) hk hL h₁, ?_⟩
  refine terminal_markov (p.extend q live) (fun h => selected (c h.1 h.2))
    (by omega : 1 ≤ n) hk hL ?_
  exact (p.extend_le q live (fun h => (selected (c h.1 h.2):ℝ))
    (fun h => Nat.cast_nonneg _)).trans h₂

end KE01.Schedule

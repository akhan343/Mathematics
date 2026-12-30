import KE01.JointBernoulli
import KE01.StackProbe

/-! # One sample step with perturbed probes and rounded Bernoulli rates

The random experiment first draws finite Rademacher probes. Each resulting
set of rounded probabilities specifies an independent Bernoulli law. -/

noncomputable section
open Matrix Finset
namespace KE01.TracePower
open KE01.Stack

/-- At most t divisions by four. -/
def rounded : ℕ → ℝ → ℝ
  | 0, _ => 1
  | t+1, x => if x ≤ 1/4 then rounded t (4*x) / 4 else 1

theorem rounded_pow (t : ℕ) (x : ℝ) : ∃ j ≤ t, rounded t x = (1/4)^j := by
  induction t generalizing x with
  | zero => exact ⟨0,le_rfl,by simp [rounded]⟩
  | succ t ih =>
    rw [rounded]
    split
    · obtain ⟨j,hj,he⟩ := ih (4*x)
      exact ⟨j+1,by omega,by rw [he, pow_succ]; ring⟩
    · exact ⟨0,by omega,by simp⟩

theorem rounded_window (t : ℕ) (x : ℝ) (hx : (1/4)^t ≤ x) :
    min 1 x ≤ rounded t x ∧ rounded t x ≤ min 1 (4*x) := by
  induction t generalizing x with
  | zero =>
    rw [pow_zero] at hx
    rw [rounded]
    exact ⟨min_le_left _ _, le_min le_rfl (by linarith)⟩
  | succ t ih =>
    rw [rounded]
    split
    next h =>
      rw [pow_succ] at hx
      obtain ⟨hl,hu⟩ := ih (4*x) (by linarith)
      rw [min_eq_right (show 4*x ≤ 1 by linarith)] at hl
      rw [min_eq_right (show x ≤ 1 by linarith)]
      exact ⟨by linarith, le_min (by linarith only [hu.trans (min_le_left _ _)])
        (by linarith only [hu.trans (min_le_right _ _)])⟩
    next h => exact ⟨min_le_left _ _, le_min le_rfl (by linarith)⟩

variable {m n L t : ℕ} {g u θ a f : ℝ}

abbrev Probes (L d : ℕ) := Fin (100*L+1) → Fin 256 → Bits d

def signsLaw (L d : ℕ) : History (Probes L d) where
  mass s := ∏ j, (draws 256 d).mass (s j)
  nn s := prod_nonneg fun j _ => (draws 256 d).nn _
  total := by
    rw [← Fintype.prod_sum (κ := fun _ => Fin 256 → Bits d)
      (fun _ : Fin (100*L+1) => (draws 256 d).mass)]
    simp [draws, Bits]

def probeRates (X : Rect m n) (Q : Mat n) (a g f : ℝ) (L t : ℕ)
    (s : Probes L (m+n)) : Rates m where
  p i := rounded t (2 * (1000*L) * g * estimate X Q a i s + f)
  pos i := by
    obtain ⟨j,_,he⟩ := rounded_pow t (2 * (1000*L) * g * estimate X Q a i s + f)
    rw [he]
    positivity
  le i := by
    obtain ⟨j,_,he⟩ := rounded_pow t (2 * (1000*L) * g * estimate X Q a i s + f)
    rw [he]
    exact pow_le_one₀ (by norm_num) (by norm_num)

theorem probe_window (X : Rect m n) (Q : Mat n) (s : Probes L (m+n))
    (hu : 0 < u) (hg : 1 ≤ g) (hf : (1/4)^t ≤ f) (hf' : f ≤ 1) (i : Fin m)
    (he : score X (g*u) i / 2 ≤ estimate X Q a i s ∧
      estimate X Q a i s ≤ 2 * score X (g*u) i) :
    let p := (probeRates X Q a g f L t s).p i
    min 1 (1000*L * score X u i) ≤ p ∧ f ≤ p ∧
      p ≤ 16*(1000*L)*g*score X (g*u) i + 4*f ∧ p ≤ 1 := by
  have hg' : 0 < g := by linarith
  have he' : 0 ≤ estimate X Q a i s :=
    (div_nonneg (score_nn X (by positivity) i) (by norm_num)).trans he.1
  exact probability_window X i hu hg (by positivity)
    ((by positivity : (0:ℝ) ≤ (1/4)^t).trans hf) hf' he
    (rounded_window _ _ (hf.trans (le_add_of_nonneg_left (by positivity))))

def experiment (r : Probes L n → Rates m) : History (Probes L n × Bits m) :=
  (signsLaw L n).extend (fun s => (r s).law) (fun _ _ => true)

theorem experiment_total (r : Probes L n → Rates m) :
    (experiment r).avg (fun _ => 1) = 1 := by
  have ht (s) : ∑ z, (r s).law.mass z = 1 := by
    simpa only [History.avg, mul_one] using (r s).total
  simp only [experiment, History.avg, History.extend, Fintype.sum_prod_type,
    ↓reduceIte, mul_one, ← Finset.mul_sum, ht]
  simp only [signsLaw]
  rw [← Fintype.prod_sum (κ := fun _ => Fin 256 → Bits n)
    (fun _ : Fin (100*L+1) => (draws 256 n).mass)]
  simp [draws, Bits]

/-- A union bound over m coordinates, followed by a conditional failure bound
for a fresh draw. Neither estimate assumes the final event is independent. -/
theorem two_stage (r : Probes L n → Rates m)
    (good : Fin m → Probes L n → Prop) [∀ i, DecidablePred (good i)]
    (result : Probes L n → Bits m → Prop) {δ ε : ℝ} (hε : 0 ≤ ε)
    (hp : ∀ i, (∑ s with ¬good i s, (signsLaw L n).mass s) ≤ δ)
    (hs : ∀ s, (∀ i, good i s) → ∃ bad : Finset (Bits m),
      (∑ z ∈ bad, (r s).law.mass z) ≤ ε ∧ ∀ z ∉ bad, result s z) :
    ∃ bad : Finset (Probes L n × Bits m),
      (∑ w ∈ bad, (experiment r).mass w) ≤ ε + m*δ ∧
      ∀ w ∉ bad, result w.1 w.2 := by
  classical
  let p := signsLaw L n
  let loss := fun s i => if ¬good i s then (1:ℝ) else 0
  let fail := fun s => ∑ z with ¬result s z, (r s).law.mass z
  have hb (s) : fail s ≤ ε + ∑ i, loss s i := by
    by_cases h : ∀ i, good i s
    · obtain ⟨bad,he,hr⟩ := hs s h
      have hh : fail s ≤ ∑ z ∈ bad, (r s).law.mass z := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => (r s).law.nn z)
        intro z hz
        by_contra hn
        exact (mem_filter.mp hz).2 (hr z hn)
      simpa [loss,h] using hh.trans he
    · push Not at h
      obtain ⟨i,hi⟩ := h
      have hh : fail s ≤ 1 := le_trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z _ _ => (r s).law.nn z))
        (r s).law.total
      have hl : loss s i ≤ ∑ j, loss s j := by
        exact single_le_sum (f := loss s) (fun _ _ => by unfold loss; split <;> norm_num)
          (mem_univ i)
      rw [show loss s i = 1 by simp [loss, hi]] at hl
      exact hh.trans (hl.trans (le_add_of_nonneg_left hε))
  have hw : p.avg fail ≤ ε + m*δ := by
    refine (p.mono hb).trans ?_
    rw [History.add, History.exchange]
    refine add_le_add (p.const hε) ?_
    calc
      _ ≤ ∑ _i : Fin m, δ := by
        apply sum_le_sum
        intro i _
        simp only [History.avg, loss, mul_ite, mul_one, mul_zero, ← sum_filter]
        exact hp i
      _ = _ := by simp
  refine ⟨univ.filter (fun w => ¬result w.1 w.2), ?_, by simp⟩
  rw [sum_filter, Fintype.sum_prod_type]
  refine le_trans (le_of_eq ?_) hw
  unfold History.avg
  apply sum_congr rfl
  intro s _
  simp only [experiment, History.extend, ↓reduceIte, mul_one,
    fail, sum_filter, Finset.mul_sum, mul_ite, mul_zero, p]

private theorem probe_error (hL : 10 ≤ L) (hm : m ≤ 2^L) :
    (m:ℝ) * (11/16)^(100*L+1) ≤ 1/(10^8 * (L:ℝ)^6) := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hl : (L:ℝ) ≤ 2^L := by
    exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
  have hq : (10:ℝ)^8 ≤ 2^(3*L) := by
    refine le_trans (b := (2:ℝ)^30) (by norm_num) ?_
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have ha : (11/16:ℝ)^(100*L+1) ≤ (1/2)^(10*L) := by
    refine le_trans (b := (11/16:ℝ)^(2*(10*L)))
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [mul_comm]
  calc
    _ ≤ (1/2:ℝ)^(10*L) * 2^L :=
      mul_le_mul ha (by exact_mod_cast hm) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity)]
      refine le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul hq (pow_le_pow_left₀ hp.le hl 6) (by positivity) (by positivity))
        (by positivity)) ?_
      rw [one_div, inv_pow, ← pow_mul, ← pow_add, mul_assoc, ← pow_add,
        show L + (3*L+L*6) = 10*L by omega, inv_mul_cancel₀ (by positivity)]

/-- The exact floor in the manuscript meets the rounding condition
using at most 5L divisions by four. -/
theorem rounding_floor {d : ℕ} (hd : 1 ≤ d) (hD : d ≤ 2^L) :
    (1/4:ℝ)^(5*L) ≤ 1/(d:ℝ)^10 ∧ 1/(d:ℝ)^10 ≤ 1 := by
  have h : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  refine ⟨?_, one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ h) |>.trans (by norm_num)⟩
  rw [one_div, inv_pow, ← one_div, show (4:ℝ) = 2^2 by norm_num, ← pow_mul,
    show 2 * (5*L) = L*10 by omega, pow_mul]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hD) _)

def Window (X : Rect m n) (u g f : ℝ) (L : ℕ) (r : Rates m) : Prop :=
  ∀ i, min 1 (1000*L * score X u i) ≤ r.p i ∧ f ≤ r.p i ∧
    r.p i ≤ 16*(1000*L)*g*score X (g*u) i + 4*f ∧ r.p i ≤ 1

/-- Simultaneous rate and spectral event for one sample step.
Q is an arbitrary symmetric matrix satisfying the indicated inverse accuracy. -/
theorem sample_step (X : Rect m n) (Q : Mat n)
    (hu : 0 < u) (hg : 1 ≤ g) (ha : a^2 = g*u)
    (hq : Qᵀ = Q) (ht : 0 < θ)
    (h : ∀ x : Vec n, let G := Xᵀ * X + (g*u) • (1 : Mat n);
                       |x ⬝ᵥ ((Q-G⁻¹) *ᵥ x)| ≤ θ * (x ⬝ᵥ (G⁻¹ *ᵥ x)))
    (hs : θ^2 * (m+n : ℕ) ≤ 1/400) (hL : 10 ≤ L) (hm : m ≤ 2^L) (hn : n ≤ 2^L)
    (hf : (1/4)^t ≤ f) (hf' : f ≤ 1) :
    let r := probeRates X Q a g f L t
    ∃ bad : Finset (Probes L (m+n) × Bits m),
      (∑ w ∈ bad, (experiment r).mass w) ≤ 2/(10^8 * (L:ℝ)^6) ∧
      ∀ w ∉ bad, Window X u g f L (r w.1) ∧ Approx X ((r w.1).S w.2 * X) u := by
  intro r
  have hgu : 0 < g*u := mul_pos (by linarith) hu
  let good := fun i (s : Probes L (m+n)) =>
    score X (g*u) i / 2 ≤ estimate X Q a i s ∧ estimate X Q a i s ≤ 2 * score X (g*u) i
  let result := fun s z => Window X u g f L (r s) ∧ Approx X ((r s).S z * X) u
  have hp (i) : (∑ s with ¬good i s, (signsLaw L (m+n)).mass s) ≤ (11/16)^(100*L+1) :=
    estimate_failure X hgu ha Q hq ht h hs i _
  have hsel (s) (hh : ∀ i, good i s) : ∃ bad : Finset (Bits m),
      (∑ z ∈ bad, (r s).law.mass z) ≤ 1/(10^8 * (L:ℝ)^6) ∧ ∀ z ∉ bad, result s z := by
    have hw : Window X u g f L (r s) := fun i => probe_window X Q s hu hg hf hf' i (hh i)
    obtain ⟨bad,hb,hgood⟩ := (r s).rows X hu hL hn (fun i => (hw i).1)
    exact ⟨bad,hb,fun z hz => ⟨hw,hgood z hz⟩⟩
  obtain ⟨bad,hb,hgood⟩ := two_stage r good result (by positivity) hp hsel
  exact ⟨bad,hb.trans ((add_le_add le_rfl (probe_error hL hm)).trans (le_of_eq (by ring))),hgood⟩

/-- Surviving paths are kept with their original masses. -/
def survivors (r : Probes L n → Rates m) (bad : Finset (Probes L n × Bits m)) :
    History (Probes L n × Bits m) where
  mass w := if w ∈ bad then 0 else (experiment r).mass w
  nn w := by split <;> simp [(experiment r).nn w]
  total := by
    refine le_trans (sum_le_sum ?_) (experiment r).total
    intro w _
    split <;> simp [(experiment r).nn w]

theorem survivors_total (r : Probes L n → Rates m) (bad : Finset (Probes L n × Bits m)) :
    (survivors r bad).avg (fun _ => 1) + ∑ w ∈ bad, (experiment r).mass w = 1 := by
  classical
  have h : ∑ w : Probes L n × Bits m with w ∈ bad, (experiment r).mass w = ∑ w ∈ bad, (experiment r).mass w := by
    simp
  rw [← h, sum_filter]
  simp only [History.avg, survivors, mul_one, ← sum_add_distrib]
  refine Eq.trans (b := (experiment r).avg (fun _ => 1)) ?_ (experiment_total r)
  apply sum_congr rfl
  intro w _
  split <;> simp

theorem survivors_avg (r : Probes L n → Rates m) (bad : Finset (Probes L n × Bits m))
    (F : Probes L n × Bits m → ℝ) :
    (survivors r bad).avg F = (signsLaw L n).avg fun s =>
      (r s).law.avg fun z => if (s,z) ∈ bad then 0 else F (s,z) := by
  simp only [History.avg, survivors, experiment, History.extend, ↓reduceIte, mul_one,
    Fintype.sum_prod_type, Finset.mul_sum, ite_mul, zero_mul, mul_ite, mul_zero, mul_assoc]

theorem survivors_bit (r : Probes L n → Rates m) (bad : Finset (Probes L n × Bits m))
    (i : Fin m) {b : ℝ} (hb : 0 ≤ b) (h : ∀ w ∉ bad, (r w.1).p i ≤ b) :
    (survivors r bad).avg (fun w => bit (w.2 i)) ≤ b := by
  rw [survivors_avg]
  refine le_trans ((signsLaw L n).mono ?_) ((signsLaw L n).const hb)
  intro s
  by_cases hp : (r s).p i ≤ b
  · refine le_trans ((r s).law.mono ?_) (((r s).marginal i).le.trans hp)
    intro z
    split <;> simp [bit_nn]
  · have hm (z) : (s,z) ∈ bad := by
      by_contra hn
      exact hp (h (s,z) hn)
    simp only [hm, ↓reduceIte]
    exact (((r s).law.const le_rfl).trans hb)

theorem survivors_weight (r : Probes L n → Rates m) (bad : Finset (Probes L n × Bits m))
    (i : Fin m) :
    (survivors r bad).avg (fun w => (Real.sqrt ((r w.1).wt w.2 i))^2) ≤ 1 := by
  have hn (s) (z) : 0 ≤ (r s).wt z i := by
    unfold Rates.wt
    split
    · exact inv_nonneg.mpr ((r s).pos i).le
    · exact le_rfl
  rw [survivors_avg]
  refine le_trans ((signsLaw L n).mono ?_) ((signsLaw L n).const zero_le_one)
  intro s
  refine le_trans ((r s).law.mono ?_) ((r s).unit_mean i).le
  intro z
  split
  · exact hn s z
  · exact (Real.sq_sqrt (hn s z)).le

/-- The conclusions on rate and squared weights are simultaneous for the
same unnormalized history of successful spectrally accurate samples. -/
theorem live_step (X : Rect m n) (Q : Mat n)
    (hu : 0 < u) (hg : 1 ≤ g) (ha : a^2 = g*u)
    (hq : Qᵀ = Q) (ht : 0 < θ)
    (h : ∀ x : Vec n, let G := Xᵀ * X + (g*u) • (1 : Mat n);
                       |x ⬝ᵥ ((Q-G⁻¹) *ᵥ x)| ≤ θ * (x ⬝ᵥ (G⁻¹ *ᵥ x)))
    (hs : θ^2 * (m+n : ℕ) ≤ 1/400) (hL : 10 ≤ L) (hm : m ≤ 2^L) (hn : n ≤ 2^L)
    (hf : (1/4)^t ≤ f) (hf' : f ≤ 1) :
    let r := probeRates X Q a g f L t
    ∃ bad : Finset (Probes L (m+n) × Bits m),
      let p := survivors r bad
      1 - 2/(10^8 * (L:ℝ)^6) ≤ p.avg (fun _ => 1) ∧
      (∀ w ∉ bad, Approx X ((r w.1).S w.2 * X) u) ∧
      (∀ i, p.avg (fun w => bit (w.2 i)) ≤ 16*(1000*L)*g*score X (g*u) i + 4*f) ∧
      (∀ i, p.avg (fun w => (Real.sqrt ((r w.1).wt w.2 i))^2) ≤ 1) := by
  intro r
  obtain ⟨bad,hb,hgood⟩ := sample_step X Q hu hg ha hq ht h hs hL hm hn hf hf'
  have hl : 1 - 2/(10^8 * (L:ℝ)^6) ≤ (survivors r bad).avg (fun _ => 1) := by
    exact sub_le_iff_le_add.mpr ((survivors_total r bad).symm.le.trans (add_le_add le_rfl hb))
  refine ⟨bad,hl,fun w hw => (hgood w hw).2,?_,survivors_weight r bad⟩
  intro i
  have hg' : 0 < g := by linarith
  have hi := score_nn X (show 0 < g*u by positivity) i
  have hf0 : 0 < f := lt_of_lt_of_le (by positivity) hf
  exact survivors_bit r bad i (by positivity) (fun w hw => ((hgood w hw).1 i).2.2.1)

/-- A shared column draw on a fixed pair, using probe rates from the
larger shift. Counts and both dual comparisons hold on the same event. -/
theorem joint_step {d : ℕ} (B : Rect n m) (F : Rect d m) (Q : Mat (n+d))
    (hu : 0 < u) (hg : 1 ≤ g) (ha : a^2 = g*u)
    (hq : Qᵀ = Q) (ht : 0 < θ)
    (h : ∀ x : Vec (n+d), let G := join B F * (join B F)ᵀ + (g*u) • (1 : Mat (n+d));
                       |x ⬝ᵥ ((Q-G⁻¹) *ᵥ x)| ≤ θ * (x ⬝ᵥ (G⁻¹ *ᵥ x)))
    (hs : θ^2 * (m+(n+d) : ℕ) ≤ 1/400) (hL : 10 ≤ L) (hm : m ≤ 2^L) (hn : n+d ≤ 2^L)
    (hf : (1/4)^t ≤ f) (hf' : f ≤ 1) :
    let X := (join B F)ᵀ
    let r := probeRates X Q a g f L t
    ∃ bad : Finset (Probes L (m+(n+d)) × Bits m),
      let p := survivors r bad
      1 - 2/(10^8 * (L:ℝ)^6) ≤ p.avg (fun _ => 1) ∧
      (∀ w ∉ bad, Joint B F ((r w.1).S w.2) u) ∧
      (∀ i, p.avg (fun w => bit (w.2 i)) ≤ 16*(1000*L)*g*score X (g*u) i + 4*f) := by
  intro X r
  obtain ⟨bad,hb,hgood,hbit,_⟩ := live_step (join B F)ᵀ Q hu hg ha hq ht
    (by simpa only [transpose_transpose] using h) hs hL hm hn hf hf'
  exact ⟨bad,hb,fun w hw => joint_of_sample B F (hgood w hw),hbit⟩

end KE01.TracePower

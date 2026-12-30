import KE01.SampleStep

/-! # Adaptive finite sampling on live subprobability histories

A branch keeps all samples of a conditional law. A dominated history
is an analytical lower bound on the true law without any renormalization.
Only histories with positive live mass need an accurate preconditioner. -/

noncomputable section
open Matrix Finset
namespace KE01.TracePower
open KE01.Stack
variable {Ω Λ : Type} [Fintype Ω] [Fintype Λ] {n m L t : ℕ} {f θ u g a : ℝ}

def totalMass (p : History Ω) := p.avg (fun _ => 1)

def branch (p : History Ω) (q : Ω → History Λ) :=
  p.extend q (fun _ _ => true)

def Dominated (p full : History Ω) : Prop := ∀ h, p.mass h ≤ full.mass h

theorem total_le (p : History Ω) : totalMass p ≤ 1 := p.const zero_le_one

theorem branch_mass (p : History Ω) (q : Ω → History Λ) (h : Ω × Λ) :
    (branch p q).mass h = p.mass h.1 * (q h.1).mass h.2 := by
  simp [branch,History.extend]

theorem branch_avg (p : History Ω) (q : Ω → History Λ) (F : Ω × Λ → ℝ) :
    (branch p q).avg F = p.avg fun h => (q h).avg fun w => F (h,w) := by
  simp only [History.avg, branch_mass, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

theorem branch_pos {p : History Ω} {q : Ω → History Λ} {h : Ω × Λ}
    (hh : 0 < (branch p q).mass h) : 0 < p.mass h.1 ∧ 0 < (q h.1).mass h.2 := by
  rw [branch_mass] at hh
  exact ⟨pos_of_mul_pos_left hh ((q h.1).nn _),pos_of_mul_pos_right hh (p.nn _)⟩

theorem branch_old (p : History Ω) (q : Ω → History Λ) (F : Ω → ℝ)
    (hF : ∀ h, 0 ≤ F h) : (branch p q).avg (fun h => F h.1) ≤ p.avg F :=
  p.inherit_bound q (fun _ _ => true) F hF

theorem branch_total (p : History Ω) (q : Ω → History Λ)
    (hq : ∀ h, totalMass (q h) = 1) : totalMass (branch p q) = totalMass p := by
  unfold totalMass
  rw [branch_avg]
  have hh (h) : (q h).avg (fun _ => 1) = 1 := hq h
  simp only [hh]

theorem branch_loss {p : History Ω} {q : Ω → History Λ} {δ : ℝ} (hd : 0 ≤ δ)
    (hq : ∀ h, 0 < p.mass h → 1 - δ ≤ totalMass (q h)) :
    totalMass p - δ ≤ totalMass (branch p q) := by
  change _ ≤ (branch p q).avg _
  rw [branch_avg]
  calc
    _ ≤ totalMass p * (1-δ) := by linarith only [mul_le_of_le_one_left hd (total_le p)]
    _ = p.avg (fun _ => 1-δ) := by simp [totalMass,History.avg,Finset.sum_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro h _
      rcases (p.nn h).eq_or_lt with hz|hp
      · simp [← hz]
      · exact mul_le_mul_of_nonneg_left (hq h hp) hp.le

theorem Dominated.trans {p q r : History Ω} (h : Dominated p q) (h' : Dominated q r) :
    Dominated p r := fun w => (h w).trans (h' w)

theorem Dominated.avg {p full : History Ω} (h : Dominated p full)
    (F : Ω → ℝ) (hf : ∀ x, 0 ≤ F x) : p.avg F ≤ full.avg F :=
  sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (h w) (hf w)

theorem Dominated.branch_mono {p full : History Ω} {q r : Ω → History Λ}
    (h : Dominated p full) (h' : ∀ w, Dominated (q w) (r w)) :
    Dominated (branch p q) (branch full r) := by
  intro w
  rw [branch_mass, branch_mass]
  exact mul_le_mul (h _) (h' _ _) ((q _).nn _) (full.nn _)

theorem Dominated.event {p full : History Ω} (h : Dominated p full)
    (E : Ω → Prop) [DecidablePred E] (hE : ∀ w, 0 < p.mass w → E w) :
    totalMass p ≤ ∑ w with E w, full.mass w := by
  rw [sum_filter]
  apply sum_le_sum
  intro w _
  rw [mul_one]
  split
  · exact h _
  next hn => exact le_of_not_gt fun hp => hn (hE w hp)

/-- Impose a deterministic size test on a surviving history. -/
def capLaw (p : History Ω) (cost : Ω → ℝ) (cap : ℝ) : History Ω where
  mass h := if cap < cost h then 0 else p.mass h
  nn h := by split <;> simp [p.nn h]
  total := by
    refine le_trans (sum_le_sum ?_) p.total
    intro h _
    split <;> simp [p.nn h]

theorem cap_mono (p : History Ω) (cost : Ω → ℝ) (cap : ℝ) :
    Dominated (capLaw p cost cap) p := by
  intro h
  simp only [capLaw]
  split <;> simp [p.nn h]

theorem cap_pos {p : History Ω} {cost : Ω → ℝ} {cap : ℝ} {h : Ω}
    (hh : 0 < (capLaw p cost cap).mass h) : 0 < p.mass h ∧ cost h ≤ cap := by
  simp only [capLaw] at hh
  split at hh
  · exact (lt_irrefl _ hh).elim
  next he => exact ⟨hh,le_of_not_gt he⟩

theorem cap_loss {p : History Ω} {cost : Ω → ℝ} {cap δ : ℝ} (hc : 0 < cap)
    (hn : ∀ h, 0 ≤ cost h) (he : p.avg cost ≤ δ * cap) :
    totalMass p - δ ≤ totalMass (capLaw p cost cap) := by
  have h : totalMass (capLaw p cost cap) + (∑ w with cap < cost w, p.mass w) = totalMass p := by
    rw [sum_filter]
    simp only [totalMass, History.avg, capLaw, mul_one, ← sum_add_distrib]
    apply sum_congr rfl
    intro w _
    split <;> simp
  exact sub_le_iff_le_add.mpr (h.symm.le.trans (add_le_add le_rfl
    ((p.cap hc hn).trans ((div_le_iff₀ hc).mpr he))))

def Accuracy (X : Rect m n) (Q : Mat n) (v θ : ℝ) : Prop :=
  Qᵀ = Q ∧ ∀ x : Vec n, let G := Xᵀ * X + v • (1 : Mat n);
    |x ⬝ᵥ ((Q-G⁻¹) *ᵥ x)| ≤ θ * (x ⬝ᵥ (G⁻¹ *ᵥ x))

def allowance (L : ℕ) : ℝ := 1/(10^8 * (L:ℝ)^6)

def multiplier (L : ℕ) (g : ℝ) : ℝ := 16*(1000*L)*g

theorem allowance_nn (L : ℕ) : 0 ≤ allowance L := by unfold allowance; positivity

theorem multiplier_nn (L : ℕ) (hg : 1 ≤ g) : 0 ≤ multiplier L g := by
  have hg' : 0 < g := by linarith
  unfold multiplier
  positivity

theorem survivors_dominated (r : Probes L n → Rates m) (bad : Finset (Probes L n × Bits m)) :
    Dominated (survivors r bad) (experiment r) := by
  intro w
  simp only [survivors]
  split <;> simp [(experiment r).nn w]

/-- One adaptive kernel. On histories already killed we take the empty
submeasure. This requires no correctness away from the support. -/
theorem conditional_live (p : History Ω) (X : Ω → Rect m n) (Q : Ω → Mat n)
    (hu : 0 < u) (hg : 1 ≤ g) (ha : a^2 = g*u) (ht : 0 < θ)
    (hQ : ∀ h, 0 < p.mass h → Accuracy (X h) (Q h) (g*u) θ)
    (hs : θ^2 * (m+n : ℕ) ≤ 1/400) (hL : 10 ≤ L) (hm : m ≤ 2^L) (hn : n ≤ 2^L)
    (hf : (1/4)^t ≤ f) (hf' : f ≤ 1) :
    let r := fun h => probeRates (X h) (Q h) a g f L t
    ∃ q : Ω → History (Probes L (m+n) × Bits m),
      (∀ h, Dominated (q h) (experiment (r h))) ∧
      (∀ h, 0 < p.mass h → 1 - 2*allowance L ≤ totalMass (q h)) ∧
      (∀ h w, 0 < (q h).mass w → Approx (X h) ((r h w.1).S w.2 * X h) u) ∧
      (∀ h i, (q h).avg (fun w => bit (w.2 i)) ≤
        multiplier L g * score (X h) (g*u) i + 4*f) ∧
      (∀ h i, (q h).avg (fun w => (Real.sqrt ((r h w.1).wt w.2 i))^2) ≤ 1) := by
  intro r
  have hg' : 0 < g := by linarith
  have hf0 : 0 < f := lt_of_lt_of_le (by positivity) hf
  have hb (h) : ∃ bad : Finset (Probes L (m+n) × Bits m),
      (0 < p.mass h → 1 - 2*allowance L ≤ totalMass (survivors (r h) bad)) ∧
      (∀ w ∉ bad, Approx (X h) ((r h w.1).S w.2 * X h) u) ∧
      (∀ i, (survivors (r h) bad).avg (fun w => bit (w.2 i)) ≤
        multiplier L g * score (X h) (g*u) i + 4*f) := by
    by_cases hh : 0 < p.mass h
    · obtain ⟨bad,hb,hs',hbit,_⟩ := live_step (X h) (Q h) hu hg ha (hQ h hh).1 ht
        (hQ h hh).2 hs hL hm hn hf hf'
      have he : 2 * allowance L = 2/(10^8 * (L:ℝ)^6) := by unfold allowance; ring
      exact ⟨bad,fun _ => by rw [he]; exact hb, hs',hbit⟩
    · refine ⟨univ,fun h' => (hh h').elim,by simp,?_⟩
      intro i
      have hi := score_nn (X h) (show 0 < g*u by positivity) i
      have hc := multiplier_nn L hg
      exact survivors_bit _ _ i (by positivity) (by simp)
  choose bad hlive happ hbit using hb
  refine ⟨fun h => survivors (r h) (bad h),fun h => survivors_dominated _ _,
    hlive,?_,hbit,fun h => survivors_weight _ _⟩
  intro h w hw
  apply happ h w
  intro he
  simp [survivors,he] at hw

end KE01.TracePower

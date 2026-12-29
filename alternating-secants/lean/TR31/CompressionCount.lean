module

public import TR31.CompressionGeneral

/-!
# Comparing the matrix bound to the lower critical rank

After cancellation the comparison depends on the half-degree l = ceil(p/2).
The resulting inequality propagates in the codimension q = N-p. A binomial
doubling estimate handles l ≥ 10. All smaller starts use exact arithmetic.
-/

@[expose] public section
namespace TR31.Compression

def halfUp (p : ℕ) := (p+1)/2

/-- Minimum dimensions for the comparison in degrees 3 through 12.
For all higher degrees the whole admissible range is covered. -/
def cutoff : ℕ → ℕ
  | 3 => 35
  | 4 => 48
  | 5 => 24
  | 6 => 27
  | 7 => 23
  | 8 => 25
  | 9 => 23
  | 10 => 25
  | 11 => 24
  | 12 => 26
  | p => 2*p

private lemma even_ratio (q l : ℕ) (hl : 1 ≤ l) :
    2*((q+2*l).choose (2*l) * (2*l-1).choose l) =
      ((q+l).choose l + (q+(l-1)).choose (l-1)) * (q+(2*l-1)).choose l := by
  let d := 2*l-1
  have hd : 2*l = d+1 := by unfold d; omega
  have hx : (2*l).choose l = 2*d.choose l := by
    rw [hd,Nat.choose_succ_left d l hl,Nat.choose_symm_of_eq_add
      (show d = (l-1)+l by unfold d; omega)]
    omega
  have h1 := Nat.choose_mul (n := q+d) (k := d) (s := l) (by unfold d; omega)
  have h2 := Nat.choose_mul (n := q+d) (k := 2*l) (s := l) (by omega)
  rw [show q+d-l = q+(l-1) by unfold d; omega,show d-l = l-1 by unfold d; omega] at h1
  rw [show q+d-l = q+(l-1) by unfold d; omega,show 2*l-l = l by omega,hx] at h2
  have h3 : (q+2*l).choose (2*l) = (q+d).choose d + (q+d).choose (2*l) := by
    rw [show q+2*l = q+d+1 by omega,Nat.choose_succ_left (q+d) (2*l) (by omega)]
  have h4 : (q+l).choose l = (q+(l-1)).choose (l-1) + (q+(l-1)).choose l := by
    rw [show q+l = q+(l-1)+1 by omega,Nat.choose_succ_left _ _ hl]
  change 2*((q+2*l).choose (2*l) * d.choose l) =
    ((q+l).choose l + (q+(l-1)).choose (l-1)) * (q+d).choose l
  rw [h3,h4]
  nlinarith only [h1,h2]

theorem ratio (p q : ℕ) (hp : 1 ≤ p) :
    2*((q+p).choose p * (2*halfUp p-1).choose (halfUp p)) =
      bound p (q+p) * (q+(2*halfUp p-1)).choose (halfUp p) := by
  let l := halfUp p
  have hl : 1 ≤ l := by unfold l halfUp; omega
  have hcases : p = 2*l-1 ∨ p = 2*l := by unfold l halfUp; omega
  change 2*((q+p).choose p * (2*l-1).choose l) = bound p (q+p) * (q+(2*l-1)).choose l
  unfold bound
  rw [Nat.add_sub_cancel]
  rcases hcases with he | he
  · rw [show p/2 = l-1 by omega,show (p-1)/2 = l-1 by omega,he,
        Nat.choose_mul (show l ≤ 2*l-1 by omega),
        show q+(2*l-1)-l = q+(l-1) by omega,show 2*l-1-l = l-1 by omega]
    ring
  · rw [show p/2 = l by omega,show (p-1)/2 = l-1 by omega,he]
    exact even_ratio q l hl

def Compare (p q : ℕ) :=
  2*(p*q+1)*(2*halfUp p-1).choose (halfUp p) ≤
    (q+(2*halfUp p-1)).choose (halfUp p)

theorem Compare.step {p q : ℕ} (hp : 3 ≤ p) (hq : 2 ≤ q)
    (h : Compare p q) : Compare p (q+1) := by
  let l := halfUp p
  let d := 2*l-1
  have hl : 2 ≤ l := by unfold l halfUp; omega
  have he : (q+d).choose l * (q+2*l) = (q+1+d).choose l * (q+l) := by
    have := Nat.choose_mul_succ_eq (q+d) l
    rw [show q+1+d = q+d+1 by omega,show q+2*l = q+d+1 by unfold d; omega]
    rwa [show q+d+1-l = q+l by unfold d; omega] at this
  have hs : (p*(q+1)+1)*(q+l) ≤ (p*q+1)*(q+2*l) := by
    have ht : q+l ≤ q*l := by nlinarith
    nlinarith [Nat.mul_le_mul_left p ht]
  change 2*(p*q+1)*d.choose l ≤ (q+d).choose l at h
  change 2*(p*(q+1)+1)*d.choose l ≤ (q+1+d).choose l
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q+l by omega)
  calc
    _ = (p*(q+1)+1)*(q+l)*(2*d.choose l) := by ring
    _ ≤ (p*q+1)*(q+2*l)*(2*d.choose l) := Nat.mul_le_mul_right _ hs
    _ = (2*(p*q+1)*d.choose l)*(q+2*l) := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ h).trans_eq he

private lemma double_choose (n l : ℕ) :
    2^l * n.choose l ≤ (2*n).choose l := by
  have h : 2^l*n.descFactorial l ≤ (2*n).descFactorial l := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.descFactorial_succ,Nat.descFactorial_succ,pow_succ]
      calc
        _ = 2*(n-l)*(2^l*n.descFactorial l) := by ring
        _ ≤ _ := Nat.mul_le_mul (by omega) ih
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    mul_left_comm] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.factorial_pos _)

private lemma exp_large (l : ℕ) (hl : 10 ≤ l) : 2*(2*l*(2*l)+1) ≤ 2^l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [pow_succ]
    nlinarith

theorem compare_start (p : ℕ) (hp : 3 ≤ p) : Compare p (cutoff p - p) := by
  by_cases h : p ≤ 18
  · interval_cases p <;> norm_num [Compare,cutoff,halfUp,Nat.choose_eq_descFactorial_div_factorial,
      Nat.descFactorial_succ,Nat.factorial]
  have hc : cutoff p = 2*p := by unfold cutoff; split <;> omega
  rw [hc,show 2*p-p = p by omega]
  let l := halfUp p
  have hl : 10 ≤ l := by unfold l halfUp; omega
  have hp' : p ≤ 2*l := by unfold l halfUp; omega
  have hle : 2*(2*l-1) ≤ p+(2*l-1) := by unfold l halfUp; omega
  exact (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 2
    (Nat.add_le_add_right (Nat.mul_le_mul hp' hp') _)).trans (exp_large l hl))).trans
    ((double_choose _ l).trans (Nat.choose_le_choose _ hle))

theorem compare_all {p N : ℕ} (hp : 3 ≤ p) (hn : 2*p ≤ N) (hc : cutoff p ≤ N) :
    Compare p (N-p) := by
  have hcut : 2*p ≤ cutoff p := by unfold cutoff; split <;> omega
  have hstep (q : ℕ) (hq : cutoff p-p ≤ q) : Compare p q := by
    induction q, hq using Nat.le_induction with
    | base => exact compare_start p hp
    | succ q hq ih => exact ih.step hp (by omega)
  exact hstep _ (by omega)

theorem bound_le_critical {p N : ℕ} (hp : 3 ≤ p) (hn : 2*p ≤ N) (hc : cutoff p ≤ N) :
    bound p N ≤ N.choose p / (p*(N-p)+1) := by
  have h := compare_all hp hn hc
  have he := ratio p (N-p) (by omega)
  rw [show N-p+p = N by omega] at he
  have hmul := (Nat.mul_le_mul_left (bound p N) h).trans_eq he.symm
  have hpos : 0 < (2*halfUp p-1).choose (halfUp p) :=
    Nat.choose_pos (by unfold halfUp; omega)
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  apply Nat.le_of_mul_le_mul_right _ hpos
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
  unfold Compare at h
  convert hmul using 1
  ring

private lemma before_cutoff {p : ℕ} (hp : 3 ≤ p) (hc : 2*p < cutoff p) :
    ¬Compare p (cutoff p-p-1) := by
  have h : p ≤ 12 := by unfold cutoff at hc; split at hc <;> omega
  interval_cases p <;> norm_num [Compare,cutoff,halfUp,Nat.choose_eq_descFactorial_div_factorial,
    Nat.descFactorial_succ,Nat.factorial]

/-- The cutoff is exact for this numerical comparison. -/
theorem bound_le_critical_iff {p N : ℕ} (hp : 3 ≤ p) (hn : 2*p ≤ N) :
    bound p N ≤ N.choose p / (p*(N-p)+1) ↔ cutoff p ≤ N := by
  refine ⟨fun h => ?_,bound_le_critical hp hn⟩
  by_contra! hlt
  have hc : Compare p (N-p) := by
    have he := ratio p (N-p) (by omega)
    rw [show N-p+p = N by omega] at he
    have hpos : 0 < bound p N := Nat.add_pos_left
      (Nat.choose_pos (show p/2 ≤ N-p+p/2 by omega)) _
    have hmul := (Nat.le_div_iff_mul_le (by omega)).mp h
    apply Nat.le_of_mul_le_mul_left _ hpos
    rw [← he]
    calc
      _ = 2*(bound p N * (p*(N-p)+1) * (2*halfUp p-1).choose (halfUp p)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hmul)
  have hstep (q : ℕ) (hq : N-p ≤ q) : Compare p q := by
    induction q, hq using Nat.le_induction with
    | base => exact hc
    | succ q hq ih => exact ih.step hp (by omega)
  exact before_cutoff hp (by omega) (hstep _ (by omega))

end TR31.Compression

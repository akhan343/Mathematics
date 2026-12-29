module
public import TR31.CubeEndpoint

/-!
# Cubic endpoints on quadratic progressions

After removing the square trace in dimension 9j+1, a first cut of width
k has an affine number of free full frames and carriers, and a quadratic
number of tagged frames and rows on each progression j modulo 9k.
-/
@[expose] public section
namespace TR31.CubeAnchor.Curve.One

def whole (j : ℕ) := 9*j.choose 2+4*j
def tagged (j : ℕ) := 9 * (j*(j-1)/2) + 4*j
def free (k j : ℕ) (hi : Bool) :=
  Cubic.low (9*j+1+k) + hi.toNat - (tagged j + 4*j)
def ord (k j : ℕ) (hi : Bool) :=
  let m := 9*j+1
  (if hi then rows (m+k) else Cubic.low (m+k)*(3*(m+k)-8)) - rows m

def endpoint (k j : ℕ) (hi : Bool) : Curve :=
  ⟨9*j+1,free k j hi,4*j,tagged j,0,ord k j hi,
    tagged (j+9*k)-tagged j,ord k (j+9*k) hi - ord k j hi,3*k*(3*k-8),36*k⟩

lemma tagged_eq (j : ℕ) : tagged j = whole j := by
  simp [tagged,whole,Nat.choose_two_right]

lemma twice_full (j : ℕ) : 2 * whole j + j = 9*j*j := by
  cases j with
  | zero => rfl
  | succ j =>
    have h := Nat.descFactorial_eq_factorial_mul_choose (j+1) 2
    norm_num [Nat.descFactorial,Nat.factorial] at h
    unfold whole
    nlinarith

lemma whole_step (j : ℕ) : whole (j+1) = whole j + (9*j+4) := by
  unfold whole
  rw [Nat.choose_succ_succ,Nat.choose_one_right]
  ring

lemma ord_eq (k j : ℕ) (hi : Bool) :
    ord k j hi = Cubic.goal (9*j+1+k) hi - (9*j+1).choose 3 := by
  simp only [ord,Cubic.goal,rows_eq]

lemma enough {k : ℕ} (hk : 4 ≤ k) (j : ℕ) :
    whole j + 4*j ≤ Cubic.low (9*j+1+k) := by
  unfold Cubic.low
  rw [Nat.le_div_iff_mul_le (by decide), Nat.le_sub_iff_add_le (by nlinarith)]
  nlinarith [twice_full j,Nat.mul_le_mul_right j hk]

lemma free_eq {k : ℕ} (hk : 4 ≤ k) (j : ℕ) (hi : Bool) :
    whole j + 4*j + free k j hi = Cubic.low (9*j+1+k) + hi.toNat := by
  rw [free,tagged_eq]
  have := enough hk j
  omega

lemma enough_ord {k : ℕ} (hk : 4 ≤ k) (j : ℕ) (hi : Bool) :
    (9*j+1).choose 3 ≤ Cubic.goal (9*j+1+k) hi := by
  cases hi
  · have h : (9*j+1).choose 3 ≤ (whole j+4*j)*(3*(9*j+1)-8) := by
      cases j with
      | zero => decide
      | succ j =>
        have hc := Nat.descFactorial_eq_factorial_mul_choose (9*(j+1)+1) 3
        norm_num [Nat.descFactorial,Nat.factorial,show 9*(j+1)+1-2=9*j+8 by omega] at hc
        rw [show 3*(9*(j+1)+1)-8=27*j+22 by omega]
        nlinarith [twice_full (j+1),congrArg (fun x => x*j) (twice_full (j+1))]
    exact h.trans (Nat.mul_le_mul (enough hk j) (by omega))
  · exact Nat.choose_le_choose 3 (by omega)

lemma enough_first {k : ℕ} (hk : 4 ≤ k) (j : ℕ) (hi : Bool) :
    Cubic.delta (9*j+1) ≤ Cubic.first (9*j+1+k) hi := by
  cases hi
  · simp only [Cubic.first,Bool.false_eq_true,ite_false,Cubic.delta]
    have hc := Nat.descFactorial_eq_factorial_mul_choose (9*j+1) 2
    norm_num [Nat.descFactorial,Nat.factorial] at hc
    nlinarith [twice_full j,enough hk j,Nat.mul_le_mul_right j hk]
  · simp only [Cubic.first,ite_true,Cubic.delta]
    have h : (9*j+1).choose 2 ≤ (9*j+1+k).choose 2 := Nat.choose_le_choose 2 (by omega)
    omega

lemma free_step {k : ℕ} (hk : 4 ≤ k) (hi : Bool) (j : ℕ) :
    free k (j+3) hi = free k j hi + (3*k-8) := by
  have h := free_eq hk (j+3) hi
  rw [show 9*(j+3)+1+k=9*j+1+k+27 by omega,Cubic.low_step,
    whole_step,whole_step,whole_step] at h
  have := free_eq hk j hi
  omega

def inc (k : ℕ) (hi : Bool) (j : ℕ) := Cubic.first (9*j+1+k) hi - Cubic.delta (9*j+1)

lemma ord_step {k : ℕ} (hk : 4 ≤ k) (hi : Bool) (j : ℕ) :
    ord k (j+3) hi = ord k j hi + inc k hi j := by
  rw [ord_eq,ord_eq,inc,show 9*(j+3)+1+k=9*j+1+k+27 by omega,
    show 9*(j+3)+1=9*j+1+27 by omega,Cubic.goal_step _ (by omega),Cubic.rows_step]
  have := enough_ord hk j hi
  have := enough_first hk j hi
  omega

lemma inc_step {k : ℕ} (hk : 4 ≤ k) (hi : Bool) (j : ℕ) :
    inc k hi (j+3) = inc k hi j + 729*k := by
  unfold inc
  rw [show 9*(j+3)+1+k=9*j+1+k+27 by omega,
    show 9*(j+3)+1=9*j+1+27 by omega,Cubic.first_step,Cubic.delta_step]
  have := enough_first hk j hi
  omega

lemma endpoint_M (k j t : ℕ) (hi : Bool) :
    (endpoint k j hi).M k t = 9*(j+9*k*t)+1 := by
  simp only [endpoint,M,H]
  ring

lemma endpoint_X {k : ℕ} (hk : 4 ≤ k) (j t : ℕ) (hi : Bool) :
    (endpoint k j hi).X k t = free k (j+9*k*t) hi := by
  have h := linear (f := fun i => free k i hi) (free_step hk hi) j (3*k*t)
  rw [show 3*(3*k*t) = 9*k*t by ring] at h
  simp only [endpoint,X,h]
  ring

lemma endpoint_Y (k j t : ℕ) (hi : Bool) :
    (endpoint k j hi).Y k t = 4*(j+9*k*t) := by
  simp only [endpoint,Y]
  ring

lemma endpoint_A (k j t : ℕ) (hi : Bool) :
    (endpoint k j hi).A k t = whole (j+9*k*t) := by
  have h := quadratic_stride (a := fun i => 9*i+4) (d := 9)
    whole_step (fun i => by ring) j (9*k) t
  rw [one_mul] at h
  simp only [endpoint,A,d2a,h,tagged_eq]
  ring

lemma endpoint_U {k : ℕ} (hk : 4 ≤ k) (j t : ℕ) (hi : Bool) :
    (endpoint k j hi).U k t = ord k (j+9*k*t) hi := by
  have h := quadratic_stride (f := fun i => ord k i hi)
    (ord_step hk hi) (inc_step hk hi) j (3*k) t
  rw [show 3*(3*k) = 9*k by ring] at h
  simp only [endpoint,U,d2u,H,h]
  ring

lemma residual {k : ℕ} (hk : 4 ≤ k) (j t : ℕ) (hi : Bool)
    (h : (endpoint k j hi).Holds k t) :
    W (Cell.cuts k 0 0) 1 (9*(j+9*k*t)+1+k)
      (residualCounts (whole (j+9*k*t)) (4*(j+9*k*t)) (free k (j+9*k*t) hi))
      (ord k (j+9*k*t) hi) := by
  unfold Holds at h
  rw [endpoint_M,endpoint_X hk,endpoint_Y,endpoint_A,endpoint_U hk] at h
  apply h.extend (by omega)
  intro i h' q
  interval_cases i <;> fin_cases q <;> simp [Cell.counts,residualCounts,endpoint]

lemma lower (base : ∀ e t, W e 0 (9*t+1) (traceCounts (whole t) (4*t)) ((9*t+1).choose 3)) {k : ℕ} (hk : 4 ≤ k) (j : ℕ) (hi : Bool)
    (h : W (Cell.cuts k 0 0) 1 (9*j+1+k)
      (residualCounts (whole j) (4*j) (free k j hi)) (ord k j hi)) :
    Cubic.goal (9*j+1+k) hi ≤ secRank 3 (9*j+1+k) (Cubic.low (9*j+1+k)+hi.toNat) := by
  have hm : Monotone (Cell.cuts k 0 0) := by
    intro i j hij
    unfold Cell.cuts
    split_ifs <;> omega
  have w := glue_first hm rfl (by simp [Cell.cuts]) (base (Cell.cuts k 0 0) j) h
  have hw := Split.W.lower w
  rw [free_eq hk,ord_eq,Nat.add_sub_of_le (enough_ord hk j hi)] at hw
  exact hw

theorem endpoints (base : ∀ e t, W e 0 (9*t+1) (traceCounts (whole t) (4*t)) ((9*t+1).choose 3)) (k : ℕ) (hk : 4 ≤ k)
    (hb : ∀ j, 1 ≤ j → j < 1 + 9*k → ∀ hi t, (endpoint k j hi).Holds k t)
    (j : ℕ) (hj : 1 ≤ j) (s : ℕ) :
    secantDim 3 (9*j+1+k) s = expectedDim 3 (9*j+1+k) s := by
  have hh (hi : Bool) :
      Cubic.goal (9*j+1+k) hi ≤ secRank 3 (9*j+1+k) (Cubic.low (9*j+1+k)+hi.toNat) := by
    apply lower base hk j hi
    let i := 1 + (j-1)%(9*k)
    let t := (j-1)/(9*k)
    have hi' : 1 ≤ i ∧ i < 1 + 9*k := by
      have := Nat.mod_lt (j-1) (by omega : 0 < 9*k)
      unfold i
      omega
    have ht : j = i+9*k*t := by
      have := Nat.mod_add_div (j-1) (9*k)
      unfold i t
      omega
    have h := residual hk i t hi (hb i hi'.1 hi'.2 hi t)
    rwa [← ht] at h
  rw [secantDim_eq_secRank]
  generalize heq : 9*j+1+k = n at hh ⊢
  have hn : 3 ≤ n := by
    -- The dimension lower bound also follows from the index restrictions.
    omega
  have hd : 3*n-8 = 3*(n-3)+1 := by omega
  have hl : Cubic.low n * (3*(n-3)+1) ≤ secRank 3 n (Cubic.low n) := by
    simpa [Cubic.goal,hd] using hh false
  have hu : n.choose 3 ≤ secRank 3 n (Cubic.low n+1) := hh true
  exact_mod_cast of_endpoints 3 n _ (secRank_one 3 n (by decide) hn).le hl hu s

#print axioms endpoints
end TR31.CubeAnchor.Curve.One

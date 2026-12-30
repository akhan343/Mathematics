import KE01.FastEmbedWalsh
import KE01.SelectorBits

/-! # Capped subsampled signed Walsh transforms

The laws below depend only on dimensions, the rank budget and the logarithmic
parameter. Sampling uses independent finite words. No row rescaling occurs.
-/
noncomputable section
open Matrix Finset
namespace KE01.FastEmbed
open Stack TracePower
variable {m d k r L : ℕ}

abbrev Ω (m : ℕ) := Bits (order m) × Bits (order m)

def limit (k L : ℕ) := 10^20 * (k+1) * L^8
def width (m k L : ℕ) := min (order m) (limit k L)
def target (k L : ℕ) : ℝ := 10^6 * (L:ℝ)^2 * (k+1)
def rate (d k L : ℕ) := rounded L (target k L / d)

theorem rate_pow (d k L : ℕ) :
    rate d k L = (1/4:ℝ)^(depth L (target k L / d)) :=
  (depth_spec _ _).2

def rates (d k L : ℕ) : Rates d where
  p _ := rate d k L
  pos _ := by rw [rate_pow]; positivity
  le _ := by rw [rate_pow]; exact pow_le_one₀ (by norm_num) (by norm_num)

def law (m k L : ℕ) : History (Ω m) :=
  branch (fair (order m)) (fun _ => (rates (order m) k L).law)

theorem total (m k L : ℕ) : totalMass (law m k L) = 1 := by
  rw [law, branch_total _ _ (fun _ => Rates.total _)]
  exact fair_total

def R (m k L : ℕ) (w : Ω m) : Rect (width m k L) m :=
  pick (width m k L) w.2 * spread m w.1

theorem upper (hm : m ≤ 2^L) (w : Ω m) (x : Vec m) :
    len2 ((R m k L w) *ᵥ x) ≤ (2:ℝ)^L * len2 x := by
  rw [R, ← mulVec_mulVec]
  refine (pick_bound _ _).trans ?_
  rw [spread_len]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast order_bound hm) (len2_nonneg x)

/-! All padding, packing and their transposes are literal coordinate moves.
The field-operation count treats index arithmetic and memory access as free.
The Walsh recursion does not form any matrix. -/

def inflate (_h : m ≤ d) (x : Vec m) : Vec d := fun i =>
  if hi : i.val < m then x ⟨i.val,hi⟩ else 0

def shrink (h : m ≤ d) (x : Vec d) : Vec m := fun i => x (Fin.castLE h i)

def gather (s : Finset (Fin d)) (x : Vec d) : Vec s.card :=
  fun j => x (s.orderEmbOfFin rfl j)

def scatter (s : Finset (Fin d)) (x : Vec s.card) : Vec d := fun i =>
  if h : i ∈ s then x ((s.orderIsoOfFin rfl).symm ⟨i,h⟩) else 0

theorem inflate_eq (h : m ≤ d) (x : Vec m) : inflate h x = extend h *ᵥ x := by
  funext i
  simp only [inflate, extend, mulVec, dotProduct, of_apply]
  split
  next hi =>
    let j : Fin m := ⟨i.val, hi⟩
    have he : i = Fin.castLE h j := by ext; rfl
    rw [sum_eq_single j]
    · simp only [ite_eq_left he, one_mul]; rfl
    · intro a _ ha
      have hn : i ≠ Fin.castLE h a := by rw [he]; simp [ha.symm]
      simp [hn]
    · simp
  next hi =>
    symm
    refine sum_eq_zero fun j _ => ?_
    have hn : i ≠ Fin.castLE h j := by rintro rfl; exact hi j.isLt
    simp [hn]

theorem shrink_eq (h : m ≤ d) (x : Vec d) : shrink h x = (extend h)ᵀ *ᵥ x := by
  funext i
  simp [shrink, extend, mulVec, dotProduct]

theorem gather_eq (s : Finset (Fin d)) (x : Vec d) :
    gather s x = (selector s)ᵀ *ᵥ x := by
  funext i
  simp [gather, selector, mulVec, dotProduct]

theorem scatter_eq (s : Finset (Fin d)) (x : Vec s.card) :
    scatter s x = selector s *ᵥ x := by
  funext i
  simp only [scatter, selector, mulVec, dotProduct, of_apply]
  split
  next hi =>
    let j := (s.orderIsoOfFin rfl).symm ⟨i,hi⟩
    have he : i = s.orderEmbOfFin rfl j := by
      rw [← coe_orderIsoOfFin_apply]
      simp [j]
    rw [sum_eq_single j]
    · simp only [ite_eq_left he, one_mul]; rfl
    · intro a _ ha
      have hn : i ≠ s.orderEmbOfFin rfl a := by rw [he]; simp [ha.symm]
      simp [hn]
    · simp
  next hi =>
    symm
    refine sum_eq_zero fun j _ => ?_
    have hn : i ≠ s.orderEmbOfFin rfl j := by rintro rfl; exact hi (s.orderEmbOfFin_mem rfl j)
    simp [hn]

def readRows (r : ℕ) (z : Bits d) (x : Vec d) : Vec r :=
  if h : selected z ≤ r then inflate h (gather (keptRows z) x) else 0

def writeRows (z : Bits d) (x : Vec r) : Vec d :=
  if h : selected z ≤ r then scatter (keptRows z) (shrink h x) else 0

theorem readRows_eq (z : Bits d) (x : Vec d) :
    readRows r z x = pick r z *ᵥ x := by
  unfold readRows pick
  split
  · erw [inflate_eq, gather_eq, mulVec_mulVec]; rfl
  · simp

theorem writeRows_eq (z : Bits d) (x : Vec r) :
    writeRows z x = (pick r z)ᵀ *ᵥ x := by
  unfold writeRows pick
  split
  · erw [scatter_eq, shrink_eq, mulVec_mulVec, transpose_mul, transpose_transpose]; rfl
  · simp

def signVec (s : Bits d) (x : Vec d) : Vec d := fun i => signs s i * x i

theorem signVec_eq (s : Bits d) (x : Vec d) :
    signVec s x = diagonal (signs s) *ᵥ x := by
  funext i
  rw [mulVec_diagonal]
  rfl

def fwd (m k L : ℕ) (w : Ω m) (x : Vec m) : Work (Vec (width m k L)) :=
  let u := (walsh (Nat.clog 2 m)).run (signVec w.1 (inflate (le_order m) x))
  ⟨readRows (width m k L) w.2 u.val, u.ops + order m⟩

def adj (m k L : ℕ) (w : Ω m) (x : Vec (width m k L)) : Work (Vec m) :=
  let u := (walsh (Nat.clog 2 m)).run (writeRows w.2 x)
  ⟨shrink (le_order m) (signVec w.1 u.val), u.ops + order m⟩

theorem fwd_val (m k L : ℕ) (w : Ω m) (x : Vec m) :
    (fwd m k L w x).val = R m k L w *ᵥ x := by
  simp only [fwd, Walsh.eval, readRows_eq, signVec_eq, inflate_eq, R, spread, ← mulVec_mulVec]

theorem adj_val (m k L : ℕ) (w : Ω m) (x : Vec (width m k L)) :
    (adj m k L w x).val = (R m k L w)ᵀ *ᵥ x := by
  simp only [adj, Walsh.eval, writeRows_eq, signVec_eq, shrink_eq, R, spread,
    transpose_mul, diagonal_transpose, Walsh.symm, ← mulVec_mulVec]

theorem fwd_cost (hm : m ≤ 2^L) (w : Ω m) (x : Vec m) :
    (fwd m k L w x).ops ≤ (L+1)*order m := by
  simp only [fwd, Walsh.count, Nat.add_mul, one_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.clog_le_of_le_pow hm)) _

theorem adj_cost (hm : m ≤ 2^L) (w : Ω m) (x : Vec (width m k L)) :
    (adj m k L w x).ops ≤ (L+1)*order m := by
  simp only [adj, Walsh.count, Nat.add_mul, one_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.clog_le_of_le_pow hm)) _

end KE01.FastEmbed

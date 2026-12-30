import KE01.Conditional

/-! # An unnormalized Walsh transform with a recursive arithmetic charge

A butterfly takes two additions or subtractions per pair. Indices are
concatenated by halves. No inverse square roots appear in this transform.
-/
noncomputable section
open Matrix Finset
namespace KE01.FastEmbed
open Stack TracePower
variable {m d t r : ℕ}

structure Walsh (d t : ℕ) where
  H : Mat d
  signs : ∀ i j, (H i j)^2 = 1
  symm : Hᵀ = H
  length : ∀ x, len2 (H *ᵥ x) = d * len2 x
  run : Vec d → Work (Vec d)
  eval : ∀ x, (run x).val = H *ᵥ x
  count : ∀ x, (run x).ops = t*d

def splitMat (H : Mat d) : Mat (d+d) :=
  of (Fin.append (fun i => Fin.append (H i) (H i))
    (fun i => Fin.append (H i) (fun j => -H i j)))

def first (x : Vec (d+d)) : Vec d := fun i => x (Fin.castAdd d i)
def second (x : Vec (d+d)) : Vec d := fun i => x (Fin.natAdd d i)

theorem split_apply (H : Mat d) (x : Vec (d+d)) :
    splitMat H *ᵥ x = Fin.append (H *ᵥ first x + H *ᵥ second x)
       (H *ᵥ first x - H *ᵥ second x) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp only [mulVec, dotProduct, splitMat, of_apply, Fin.sum_univ_add, Fin.append_left,
      Fin.append_right, first, second, Pi.add_apply, Pi.neg_apply, neg_mul,
      sum_neg_distrib, sub_eq_add_neg]

def double (W : Walsh d t) : Walsh (d+d) (t+1) where
  H := splitMat W.H
  signs := by
    intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp only [splitMat, of_apply, Fin.append_left, Fin.append_right, neg_sq, W.signs]
  symm := by
    have he (i j) : W.H j i = W.H i j := congrArg (fun M : Mat d => M i j) W.symm
    ext i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp only [transpose_apply, splitMat, of_apply, Fin.append_left, Fin.append_right, he]
  length := by
    intro x
    have hx : len2 x = len2 (first x) + len2 (second x) := by
      simp only [len2_sum, Fin.sum_univ_add, first, second]
    have h (a b : Vec d) :
        len2 (Fin.append (a+b) (a-b)) = 2*(len2 a + len2 b) := by
      simp only [len2_sum, Fin.sum_univ_add, Fin.append_left, Fin.append_right,
        Pi.add_apply, Pi.sub_apply, ← sum_add_distrib, Finset.mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [split_apply, h, W.length, W.length, hx, Nat.cast_add]
    ring
  run x :=
    let a := W.run (first x)
    let b := W.run (second x)
    ⟨Fin.append (a.val + b.val) (a.val - b.val), a.ops + b.ops + 2*d⟩
  eval := by intro x; simp only [split_apply, W.eval]
  count := by intro x; simp only [W.count]; ring

def walsh : (t : ℕ) → Walsh (2^t) t := by
  intro t
  induction t with
  | zero =>
    rw [pow_zero]
    exact ⟨1, by intro i j; simp [Matrix.one_apply, Subsingleton.elim i j],
      transpose_one, by intro x; simp, fun x => ⟨x,0⟩, by intro x; simp, by simp⟩
  | succ t ih =>
    rw [pow_succ, Nat.mul_two]
    exact double ih

abbrev order (m : ℕ) := 2 ^ Nat.clog 2 m

theorem le_order (m : ℕ) : m ≤ order m := Nat.le_pow_clog (by decide) _

theorem order_pos (m : ℕ) : 0 < order m := by unfold order; positivity

theorem order_bound {L : ℕ} (hm : m ≤ 2^L) : order m ≤ 2^L :=
  Nat.pow_le_pow_right (by decide) (Nat.clog_le_of_le_pow hm)

theorem order_linear (hm : 0 < m) : order m ≤ 2*m := by
  by_cases h : m = 1
  · simp [order,h]
  have hc := Nat.pow_pred_clog_lt_self 2 (show 1 < m by omega)
  unfold order
  rw [Nat.pred_eq_sub_one] at hc
  calc
    _ ≤ 2 ^ (Nat.clog 2 m - 1 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 2*m := by rw [pow_succ]; omega

def extend (h : m ≤ d) : Rect d m :=
  of fun i j => if i = Fin.castLE h j then 1 else 0

theorem extend_gram (h : m ≤ d) : (extend h)ᵀ * extend h = 1 := by
  ext i j
  simp [extend, Matrix.mul_apply, Matrix.one_apply, Function.swap, eq_comm]

theorem frame_len {Q : Rect m d} (hQ : Qᵀ * Q = 1) (x : Vec d) :
    len2 (Q *ᵥ x) = len2 x := by
  unfold len2
  rw [dotProduct_mulVec, vecMul_mulVec, hQ, vecMul_one]

theorem extend_len (h : m ≤ d) (x : Vec m) : len2 (extend h *ᵥ x) = len2 x :=
  frame_len (extend_gram h) x

theorem restr (z : Bits d) (x : Vec d) :
    len2 ((pad z)ᵀ *ᵥ x) = ∑ i, if z i then (x i)^2 else 0 := by
  rw [← sum_filter, len2_sum]
  let s := keptRows z
  let e : Fin s.card ↪o Fin d := s.orderEmbOfFin rfl
  change (∑ i : Fin s.card, (((selector s)ᵀ *ᵥ x) i)^2) = ∑ i ∈ s, (x i)^2
  refine sum_bij (fun i _ => e i) (fun i _ => s.orderEmbOfFin_mem rfl i)
    (fun _ _ _ _ hij => e.injective hij) ?_ ?_
  · intro i hi
    have hr : i ∈ Set.range e := by
      unfold e
      rw [s.range_orderEmbOfFin rfl]
      exact hi
    obtain ⟨j, hj⟩ := hr
    exact ⟨j, mem_univ _, hj⟩
  · intro i _
    simp [selector, e, mulVec, dotProduct]

def pick (r : ℕ) (z : Bits d) : Rect r d :=
  if h : selected z ≤ r then extend h * (pad z)ᵀ else 0

theorem pick_len (z : Bits d) (h : selected z ≤ r) (x : Vec d) :
    len2 (pick r z *ᵥ x) = ∑ i, if z i then (x i)^2 else 0 := by
  rw [pick, dite_eq_left h, ← mulVec_mulVec, extend_len, restr]

theorem pick_bound (z : Bits d) (x : Vec d) : len2 (pick r z *ᵥ x) ≤ len2 x := by
  by_cases h : selected z ≤ r
  · rw [pick_len _ h, len2_sum x]
    refine sum_le_sum fun i _ => ?_
    split
    · exact le_rfl
    · exact sq_nonneg _
  · simpa [pick,h,len2] using len2_nonneg x

def spread (m : ℕ) (s : Bits (order m)) : Rect (order m) m :=
  (walsh (Nat.clog 2 m)).H * diagonal (Stack.signs s) * extend (le_order m)

theorem spread_len (s : Bits (order m)) (x : Vec m) :
    len2 (spread m s *ᵥ x) = order m * len2 x := by
  have hd (y : Vec (order m)) : len2 (diagonal (Stack.signs s) *ᵥ y) = len2 y := by
    rw [len2_sum, len2_sum y]
    refine sum_congr rfl fun i _ => ?_
    rw [mulVec_diagonal]
    simp only [Stack.signs]
    split <;> simp
  rw [spread, ← mulVec_mulVec, ← mulVec_mulVec, Walsh.length, hd, extend_len]

end KE01.FastEmbed

import KE01.Wedges

/-! # A sparse residual block after adaptive row and column draws

Split selected rows according to whether their marginal is at most
twice a fixed leading component. Use the conditional marginal for
the second draw. These labels are analytical and require no extra tape.
-/
noncomputable section
open Matrix Finset
open scoped Classical
namespace KE01.TracePower.Arrow
open Stack
variable {n : ℕ} {Λ : Type} [Fintype Λ] {a b e : ℝ}
  {r : Rates n} {p : History (Bits n)} {q : Bits n → History Λ}
  {β : Bits n → Λ → Bits n} {μ ν : Vec n} {F : Mat n}

def small (v w : ℝ) (z : Bool) := if w ≤ 2*v then z else false
def other (v w : ℝ) (z : Bool) := if w ≤ 2*v then false else z

theorem partition (v w : ℝ) (z : Bool) :
    bit (small v w z) + bit (other v w z) = bit z := by
  unfold small other
  split <;> simp [bit]

def marginal (q : Bits n → History Λ) (β : Bits n → Λ → Bits n)
    (z : Bits n) (j : Fin n) := (q z).avg (fun y => bit (β z y j))

def rows (μ : Vec n) (r : Rates n) (z : Bits n) : Bits n :=
  fun i => other (μ i) (r.p i) (z i)

def cols (ν : Vec n) (q : Bits n → History Λ) (β : Bits n → Λ → Bits n)
    (z : Bits n) (y : Λ) : Bits n :=
  fun j => other (ν j) (marginal q β z j) (β z y j)

theorem labels {Ω : Type} [Fintype Ω] (s : History Ω) (X : Ω → Bits n) (u : Vec n)
    (hu : ∀ i, 0 ≤ u i) :
    s.avg (fun w => ∑ i, bit (small (u i) (s.avg (fun t => bit (X t i))) (X w i))) ≤
      2 * ∑ i, u i := by
  rw [History.exchange,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : s.avg (fun t => bit (X t i)) ≤ 2 * u i
  · simpa only [small,ite_eq_left hi] using hi
  · simp only [small,ite_eq_right hi]
    exact (s.const (by simp [bit] : 0 ≤ bit false)).trans (by simp [bit,hu i])

theorem exceptions (S : Finset (Fin n × Fin n))
    (hp : Dominated p r.law) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hr : ∀ i, r.p i ≤ μ i + a)
    (hf : ∀ i j, 0 ≤ F i j) (hs : ∀ j, e + ∑ i, F i j ≤ b)
    (hq : ∀ z, 0 < p.mass z → ∀ j, marginal q β z j ≤ ν j + e +
       ∑ i, r.wt z i * F i j) :
    p.avg (fun z => (q z).avg fun y =>
      (kept S (rows μ r z) (cols ν q β z y):ℝ)) ≤
      4*a*b*S.card + 2 * (∑ i, ∑ j, F i j) := by
  have hc : Wedges.Conditional p q (cols ν q β) r 2 (fun _ => e) F := by
    intro z hz j
    have hz' : 0 ≤ ∑ i, r.wt z i * F i j := by
      apply sum_nonneg
      intro i _
      apply mul_nonneg _ (hf i j)
      unfold Rates.wt
      split
      · exact inv_nonneg.mpr (r.pos _).le
      · exact le_rfl
    by_cases h : marginal q β z j ≤ 2*ν j
    · simp only [cols,other,ite_eq_left h]
      exact ((q z).const (by simp [bit] : 0 ≤ bit false)).trans
        (by simp only [bit,Bool.false_eq_true,↓reduceIte]; positivity)
    · simp only [cols,other,ite_eq_right h]
      change marginal q β z j ≤ _
      linarith only [h,hq z hz j]
  have hpair (i j : Fin n) :
      p.avg (fun z => bit (rows μ r z i) * (q z).avg
        (fun y => bit (cols ν q β z y j))) ≤ 4*a*b + 2*F i j := by
    by_cases h : r.p i ≤ 2*μ i
    · simp only [rows,other,ite_eq_left h,bit,Bool.false_eq_true,↓reduceIte,zero_mul]
      have hx := hf i j
      exact (p.const le_rfl).trans (by positivity)
    · simp only [rows,other,ite_eq_right h]
      let u : Vec n := fun t => if t=i then a else r.p t
      have hu (t : Fin n) : r.p t ≤ 2*u t := by
        unfold u
        split
        next heq => subst t; linarith only [h,hr i]
        next => linarith only [r.pos t]
      refine (Wedges.pair (a:=u) (b:=fun _ => b) hp (by norm_num) hu
        (fun _ => he) hf hs hc i j).trans_eq ?_
      simp only [u,ite_true]
      ring
  rw [expected_kept]
  refine (sum_le_sum (fun ij _ => hpair ij.1 ij.2)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,mul_comm (S.card:ℝ)]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← Fintype.sum_prod_type' (fun i j : Fin n => F i j)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun ij _ _ => hf ij.1 ij.2)

#print axioms exceptions
end KE01.TracePower.Arrow

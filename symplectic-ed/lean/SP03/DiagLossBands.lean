module
public import SP03.FourSplitThirtyTwo
public import SP03.BoundaryRouteContact

/-! Finite common supports and exact coefficient bounds over a Hahn field of exponents ℚ. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagonalLoss
open Matrix Gauge.Plane.Pole PrimeLift PrimeFiber
variable {m n : ℕ} {D V : ComplexMat m} {U Z : Mat m F}


open HahnSeries
variable {R I : Type} [CommRing R] {x y : HahnSeries ℚ R} {a b q : ℚ}

def Lower (a : ℚ) (x : HahnSeries ℚ R) := ∀ q, q<a → x.coeff q=0

theorem Lower.mul (u : Lower a x) (v : Lower b y) :
    Lower (a+b) (x*y) := by
  intro q l
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ij h
  have k := (Finset.mem_antidiagonal.mp h).2.2
  rcases lt_or_ge ij.1 a with e|e
  · rw [u _ e,zero_mul]
  rw [v _ (by linarith),mul_zero]

theorem split_head (u : Lower 0 x) :
    ∃ p : ℚ, 0 < p ∧ Lower p (x-C (x.coeff 0)) := by
  let y := x - C (x.coeff 0)
  have h : ∀ a ≤ 0, y.coeff a=0 := by
    intro r v
    change (x-single (0:ℚ) (x.coeff 0)).coeff r=0
    rw [coeff_sub,coeff_single]
    rcases v.eq_or_lt with rfl|l
    · simp
    simp [l.ne,u r l]
  by_cases t : y=0
  · exact ⟨1,one_pos,fun r _ => by change y.coeff r = _; rw [t,coeff_zero]⟩
  exact ⟨y.order,lt_of_not_ge (fun w => t (coeff_order_eq_zero.mp (h y.order w))),
    fun _ l => coeff_eq_zero_of_lt_order l⟩

theorem Lower.head (u : Lower a x) (v : Lower b (y-C (y.coeff 0))) (l : q<a+b) :
    (x*y).coeff q=x.coeff q*y.coeff 0 := by
  have k := (u.mul v) _ l
  rw [mul_sub,coeff_sub,sub_eq_zero] at k
  rw [k]
  change (x*single (0:ℚ) (y.coeff 0)).coeff q=_
  rw [coeff_mul_single,sub_zero]

theorem Lower.const_coeff (u : Lower 0 x) (v : Lower 0 y) :
    (x*y).coeff 0=x.coeff 0*y.coeff 0 := by
  obtain ⟨b,z,h⟩ := split_head v
  exact u.head h (by linarith)

theorem common_gap (g : I → HahnSeries ℚ R) (l : Finset I) (t : ∀ i, Lower 0 (g i)) :
    ∃ p : ℚ, 0 < p ∧ ∀ i ∈ l, Lower p (g i-C ((g i).coeff 0)) := by
  classical
  induction l using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | insert i l _ ih =>
    obtain ⟨p,u,h⟩ := ih
    obtain ⟨q,v,y⟩ := split_head (t i)
    refine ⟨min p q,lt_min u v,?_⟩
    intro j a r k
    rcases Finset.mem_insert.mp a with rfl|e
    · exact y r (k.trans_le (min_le_right _ _))
    exact h _ e r (k.trans_le (min_le_left _ _))

theorem union_pwo (g : I → HahnSeries ℚ R) (l : Finset I) :
    (⋃ i ∈ l, (g i).support).IsPWO := by
  classical
  induction l using Finset.induction_on with
  | empty => simp
  | insert i l _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (g i).isPWO_support.union ih

theorem family_pwo [Fintype I] (g : I → HahnSeries ℚ R) (w : ℚ → R)
    (h : ∀ q, (∀ i, (g i).coeff q=0) → w q=0) :
    (Function.support w).IsPWO := by
  apply (union_pwo g Finset.univ).mono
  intro q v
  by_contra k
  exact v (h _ fun i => by
    by_contra n
    exact k (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Finset.mem_univ i,n⟩⟩))

end SP03.Series.DiagonalLoss
end

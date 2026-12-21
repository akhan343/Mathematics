module
public import SP03.InitialProduct

/-! Exactly two possible orders for differences of scaled critical
values. A collision is always separated by the linear coefficient. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix HahnSeries
variable {m : ℕ} {U : ComplexMat m} {x y : Branches U}

def scaledValue (x : Branches U) := value (datum U) (scale x.val)

theorem price_zero (a : AlgebraicIndependent ℚ (flat U)) (x : Branches U) :
    (scaledValue x).coeff 0 = value U (limit x.val) := by
  obtain ⟨t,h,e⟩ := integral_price a x
  rw [scaledValue,← h]
  exact e

theorem price_first (a : AlgebraicIndependent ℚ (flat U)) (n : x ≠ y)
    (q : limit x.val=limit y.val) :
    (scaledValue x-scaledValue y).coeff 1 ≠ 0 := by
  intro e
  have w := detects_difference a x.property y.property e
  rw [part_sub,sub_eq_zero] at w
  obtain ⟨P,Q,h,g,_⟩ := local_correspondence a (central_at a x.property)
  let X : Above U (limit x.val) := ⟨x.val,x.property,rfl⟩
  let Y : Above U (limit x.val) := ⟨y.val,y.property,q.symm⟩
  have eq : transverse P Q X=transverse P Q Y := by
    simp only [transverse,X,Y,part_flip_all,w]
  have k := transverse_injective a h g eq
  exact n (Subtype.ext (congrArg (fun z : Above U (limit x.val) => z.val) k))

theorem order_at {s : F} {t : ℚ} (n : s.coeff t ≠ 0) (l : ∀ q < t, s.coeff q=0) :
    s.order=t := by
  refine le_antisymm (order_le_of_coeff_ne_zero n) (le_of_not_gt fun b => ?_)
  exact ne_zero_of_coeff_ne_zero n (coeff_order_eq_zero.mp (l _ b))

open Classical in
theorem price_order (a : AlgebraicIndependent ℚ (flat U)) (n : x ≠ y) :
    (scaledValue x-scaledValue y).order =
      if limit x.val=limit y.val then 1 else 0 := by
  split
  next e =>
    have d : low 1 (scale x.val-scale y.val) := by
      have s := first_order a x.property
      rw [e] at s
      simpa only [sub_sub_sub_cancel_right] using s.sub (first_order a y.property)
    apply order_at (price_first a n e)
    intro t l
    exact price (U:=U) ⟨integral_scale a x.property,e⟩
      ⟨integral_scale a y.property,rfl⟩ (d.mono l.le) (by
        rw [low_iff.mp d t l,pairing,mul_zero,trace_zero])
  next e =>
    apply order_at
    · rw [coeff_sub,price_zero a,price_zero a,sub_ne_zero]
      exact fun h => e (centre_value_injective a (central_at a x.property)
        (central_at a y.property) h)
    · obtain ⟨s,u,_⟩ := integral_price a x
      obtain ⟨t,v,_⟩ := integral_price a y
      rw [scaledValue,scaledValue,← u,← v]
      exact nonneg (s-t).property

theorem order_product {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, f i ≠ 0) : (∏ i ∈ s, f i).order=∑ i ∈ s, (f i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s e ih =>
    have n : ∀ j ∈ s, f j ≠ 0 := fun j u => h _ (Finset.mem_insert_of_mem u)
    rw [Finset.prod_insert e,Finset.sum_insert e,order_mul (h i (Finset.mem_insert_self _ _))
      (Finset.prod_ne_zero_iff.mpr n),ih n]

theorem derivative_at_value {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → F) (i : ι) :
    (Polynomial.derivative (valueProduct v)).eval (v i)=
      ∏ j ∈ Finset.univ.erase i, (v i-v j) := by
  rw [valueProduct,Polynomial.derivative_prod_finset,Polynomial.eval_finsetSum,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [Polynomial.eval_prod]
  · intro j _ e
    rw [Polynomial.eval_mul,Polynomial.eval_prod]
    apply mul_eq_zero_of_left
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm e,Finset.mem_univ _⟩) (by simp)

end SP03.Series
end

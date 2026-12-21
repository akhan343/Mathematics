module
public import SP03.JetSingularFormula

/-! Simultaneous Lyapunov corrections over the Hahn field and its residue field. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open Matrix
set_option maxHeartbeats 2500000

/-- Nonnegative Hahn exponents, with a specified constant coefficient. -/
def OverCoeff (x₀ : ℂ) (x : F) :=
  (∀ r < 0, x.coeff r = 0) ∧ x.coeff 0 = x₀

def Over₂ (M₀ : Block ℂ) (M : Block F) := ∀ i j, OverCoeff (M₀ i j) (M i j)

namespace OverCoeff
variable {x y : F} {a b : ℂ}

theorem ne (h : OverCoeff a x) (v : a ≠ 0) : x ≠ 0 :=
  HahnSeries.ne_zero_of_coeff_ne_zero (h.2.trans_ne v)

theorem add (h : OverCoeff a x) (k : OverCoeff b y) : OverCoeff (a+b) (x+y) := by
  refine ⟨fun r t => ?_,?_⟩
  · rw [HahnSeries.coeff_add,h.1 _ t,k.1 _ t,add_zero]
  rw [HahnSeries.coeff_add,h.2,k.2]

theorem sub (h : OverCoeff a x) (k : OverCoeff b y) : OverCoeff (a-b) (x-y) := by
  refine ⟨fun r t => ?_,?_⟩
  · rw [HahnSeries.coeff_sub,h.1 _ t,k.1 _ t,sub_zero]
  rw [HahnSeries.coeff_sub,h.2,k.2]

theorem mul (h : OverCoeff a x) (k : OverCoeff b y) : OverCoeff (a*b) (x*y) := by
  refine ⟨fun r t => ?_,?_⟩
  · rw [coeff_product h.1 k.1 (show r ≤ 0+0 by simpa using t.le),ite_eq_right (by simpa using t.ne)]
  rw [coeff_product h.1 k.1 (show (0:ℚ) ≤ 0+0 by simp),ite_eq_left (by simp),h.2,k.2]

theorem inv (h : OverCoeff a x) (v : a ≠ 0) : OverCoeff a⁻¹ x⁻¹ := by
  have l := h.ne v
  have m := HahnSeries.order_mul l (inv_ne_zero l)
  rw [mul_inv_cancel₀ l,HahnSeries.order_one] at m
  have w := HahnSeries.order_le_of_coeff_ne_zero (h.2.trans_ne v)
  have u : ∀ r < 0, (x⁻¹).coeff r = 0 :=
    fun _ _ => HahnSeries.coeff_eq_zero_of_lt_order (by linarith)
  have k := (h.mul (show OverCoeff ((x⁻¹).coeff 0) x⁻¹ from ⟨u,rfl⟩)).2
  rw [mul_inv_cancel₀ l,HahnSeries.coeff_one] at k
  refine ⟨u,?_⟩
  apply mul_left_cancel₀ v
  rw [mul_inv_cancel₀ v,← k]
  simp

end OverCoeff

variable {M₀ B₀ : Block ℂ} {M B : Block F}

theorem Over₂.tr (h : Over₂ M₀ M) : Over₂ M₀ᵀ Mᵀ := fun i j => h j i

theorem Over₂.det (h : Over₂ M₀ M) : OverCoeff M₀.det M.det := by
  rw [det_fin_two,det_fin_two]
  exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

theorem Over₂.trace (h : Over₂ M₀ M) : OverCoeff M₀.trace M.trace := by
  rw [trace_fin_two,trace_fin_two]
  exact (h 0 0).add (h 1 1)

theorem Over₂.num (h : Over₂ M₀ M) (k : Over₂ B₀ B) :
    Over₂ (lyapNum M₀ B₀) (lyapNum M B) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [lyapNum] <;>
    repeat first | exact h _ _ | exact k _ _ | apply OverCoeff.mul |
      apply OverCoeff.add | apply OverCoeff.sub

theorem Over₂.left (hm : Over₂ M₀ M) (hb : Over₂ B₀ B)
    (hd : M₀.det ≠ 0) (ht : M₀.trace ≠ 0) :
    Over₂ (lyapLeft M₀ B₀) (lyapLeft M B) := by
  intro i j
  exact ((hm.det.mul hm.trace).inv (mul_ne_zero hd ht)).mul (hm.num hb i j)

theorem Over₂.right (hm : Over₂ M₀ M) (hb : Over₂ B₀ B)
    (hd : M₀.det ≠ 0) (ht : M₀.trace ≠ 0) :
    Over₂ (lyapRight M₀ B₀) (lyapRight M B) :=
  hm.tr.left hb.tr (by simpa using hd) (by simpa using ht)

theorem liftLeft (hm : Over₂ M₀ M) (hb : Over₂ B₀ B)
    (hd : M₀.det ≠ 0) (ht : M₀.trace ≠ 0) :
    ∃ (L₀ : Block ℂ) (L : Block F), Over₂ L₀ L ∧ L₀ᵀ=L₀ ∧
      (B₀+L₀*M₀)ᵀ= -(B₀+L₀*M₀) ∧ Lᵀ=L ∧ (B+L*M)ᵀ= -(B+L*M) :=
  ⟨_,_,hm.left hb hd ht,lyapLeft_sym _ _,lyapLeft_skew _ _ hd ht,
    lyapLeft_sym _ _,lyapLeft_skew _ _ (hm.det.ne hd) (hm.trace.ne ht)⟩

theorem liftRight (hm : Over₂ M₀ M) (hb : Over₂ B₀ B)
    (hd : M₀.det ≠ 0) (ht : M₀.trace ≠ 0) :
    ∃ (L₀ : Block ℂ) (L : Block F), Over₂ L₀ L ∧ L₀ᵀ=L₀ ∧
      (B₀+M₀*L₀)ᵀ= -(B₀+M₀*L₀) ∧ Lᵀ=L ∧ (B+M*L)ᵀ= -(B+M*L) :=
  ⟨_,_,hm.right hb hd ht,lyapRight_sym _ _,lyapRight_skew _ _ hd ht,
    lyapRight_sym _ _,lyapRight_skew _ _ (hm.det.ne hd) (hm.trace.ne ht)⟩

#print axioms solveLeft
#print axioms solveRight
#print axioms liftLeft
#print axioms liftRight

end SP03.Series.Jet
end

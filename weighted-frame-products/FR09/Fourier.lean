module
public import FR09.Signal
public import FR09.Phases
public import FR09.Circulant

/-! Fourier criteria in a finite abelian group, with an unnormalised character table. -/
@[expose] public section
noncomputable section
open Matrix
namespace FR09.QS
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {D : G → G → ℂ} {f h : G → ℂ} {g : ℂ} {r : ℝ}

theorem Model.inversion (m : Model D f h g r) (a : G → ℂ) (x : G) :
    ∑ k, ft D a k * D k (-x) = a x * (r : ℂ)^2 := by
  simp only [ft, Finset.sum_mul, mul_assoc, ← m.add]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, m.col, impulse, ← sub_eq_add_neg, sub_eq_zero]
  simp

theorem Model.inj (m : Model D f h g r) (a b : G → ℂ)
    (he : ∀ k, ft D a k = ft D b k) : a = b := by
  ext x
  have hc := m.inversion a x
  simp only [he, m.inversion] at hc
  exact mul_right_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr m.pos.ne')) hc.symm

theorem Model.ft_convolution (m : Model D f h g r) (a b : G → ℂ) (k : G) :
    ft D (circulant a *ᵥ b) k = ft D a k * ft D b k := by
  simp only [ft, mulVec, dotProduct, circulant_apply, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_mul (f := fun x => a x * D k x), mul_comm (∑ x, a x * D k x), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight j) _ _ fun x => ?_
  rw [Equiv.subRight_apply]
  conv_lhs => rhs; rw [← sub_add_cancel x j, m.add]
  ring

def flatHerm (a : G → ℂ) : Prop :=
  a 0 = 0 ∧ (∀ j, j ≠ 0 → ‖a j‖ = 1) ∧ ∀ j, a (-j) = star (a j)

theorem Model.pair (m : Model D f h g r) {N : ℕ} {a b : G → ℂ}
    (ha : flatHerm a) (hb : flatHerm b)
    (he : ∀ k, (N - 1 : ℂ) * ft D a k ^ 2 + ft D b k ^ 2 =
      (N : ℂ) * (Fintype.card G - 1 : ℂ)) : PhasePair (circulant a) (circulant b) N := by
  have herm (x : G → ℂ) (hx : flatHerm x) : (circulant x)ᴴ = circulant x := by
    ext i j
    rw [conjTranspose_apply, circulant_apply, circulant_apply, ← hx.2.2, neg_sub]
  refine ⟨herm a ha, herm b hb, by simp [ha.1], by simp [hb.1],
    fun i j hij => ha.2.1 _ (sub_ne_zero.mpr hij),fun i j hij => hb.2.1 _ (sub_ne_zero.mpr hij),
    circulant_mul_comm _ _, ?_⟩
  rw [circulant_mul, circulant_mul, ← circulant_smul, ← circulant_add,
    ← circulant_single_one, ← circulant_smul, circulant_inj]
  apply m.inj
  intro k
  have add (x y : G → ℂ) : ft D (x+y) k = ft D x k + ft D y k := by
    simp [ft,add_mul,Finset.sum_add_distrib]
  have scl (t : ℂ) (x : G → ℂ) : ft D (t • x) k = t * ft D x k := by
    simp [ft, mul_assoc, Finset.mul_sum]
  rw [add,scl,scl,m.ft_convolution,m.ft_convolution]
  simpa [ft,Pi.single_apply,m.zero, pow_two] using he k

end FR09.QS

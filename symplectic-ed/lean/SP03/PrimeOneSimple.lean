module
public import SP03.PrimeOneBoundary

/-! A nonsingular geometric fiber above the datum diag(1,0) in characteristic three. -/
@[expose] public section
noncomputable section
namespace SP03.PrimeFiber.One
open Matrix PrimeLift RankOne
variable {K : Type} [Field K]

variable [CharP K 3]
theorem three : (3:K) = 0 := by exact_mod_cast (CharP.cast_eq_zero K 3)
theorem two : (2:K) ≠ 0 := by
  intro e
  have k := three (K:=K)
  exact one_ne_zero (show (1:K)=0 by linear_combination k-e)

def diagonalAt (a : K) : Mat 1 K := single l l a + single r r a⁻¹

omit [CharP K 3] in
theorem diagonal_entries (a : K) :
    diagonalAt a l l = a ∧ diagonalAt a l r = 0 ∧
    diagonalAt a r l = 0 ∧ diagonalAt a r r = a⁻¹ := by
  simp [diagonalAt,l,r]

theorem describe {Y : Mat 1 K} (v : eqs (datum K) Y = 0) :
    Y l l * Y r r = 1 ∧ Y l r = 0 ∧ Y r l = 0 ∧
      Y l l - (Y l l)^2 + (Y r r)^2 = 0 := by
  obtain ⟨a,b,c,d⟩ := constraints two v
  have z : Y l r = 0 := by simpa [datum,twist,l,r] using c
  have w : Y l l * Y r r=1 := by simpa [volume,z] using a
  have i : Y r r ≠ 0 := right_ne_zero_of_mul_eq_one w
  have j : datum K l r = 0 := by simp [datum,l,r]
  have k : datum K r r = 0 := by simp [datum,l,r]
  have h : Y r l=0 := by simpa [j,k,z,i] using d
  have t : datum K l l=1 := by simp [datum]
  refine ⟨w,z,h,?_⟩
  simp only [balance,t,k,z,h] at b
  linear_combination b

theorem reduce_zero {Y : Mat 1 K} (v : eqs (datum K) Y = 0) :
    Y = diagonalAt (Y l l) ∧ (Y l l)^4 - (Y l l)^3 - 1 = 0 := by
  obtain ⟨a,b,c,d⟩ := describe v
  obtain ⟨s,t,w,y⟩ := diagonal_entries (Y l l)
  refine ⟨ext_one s.symm (b.trans t.symm) (c.trans w.symm) ((inv_eq_of_mul_eq_one_right a).symm.trans
    y.symm),?_⟩
  linear_combination -(Y l l)^2*d + (Y l l * Y r r + 1)*a

omit [CharP K 3] in
theorem produce {a : K} (h : a^4-a^3-1=0) : eqs (datum K) (diagonalAt a)=0 := by
  have z : a ≠ 0 := by intro n; simp [n] at h
  have j : a-a^2+(a⁻¹)^2=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 z)
    rw [mul_zero,mul_add,← mul_pow,mul_inv_cancel₀ z]
    linear_combination -h
  obtain ⟨s,t,w,y⟩ := four_entries (datum K) (diagonalAt a)
  apply ext_one
  · rw [s]; simp [datum,diagonalAt,l,r]
  · rw [w]; simp [datum,diagonalAt,l,r,volume,balance,mul_inv_cancel₀ z]; linear_combination j
  · rw [y]; simp [datum,diagonalAt,l,r,volume,balance,mul_inv_cancel₀ z]; linear_combination j
  · rw [t]; simp [datum,diagonalAt,l,r]

theorem tangent {Y H : Mat 1 K} (e : eqs (datum K) Y=0)
    (h : slope (datum K) Y H=0) : H=0 := by
  obtain ⟨v,z,t,k⟩ := describe e
  have s : Y l l ≠ 0 := left_ne_zero_of_mul_eq_one v
  have d : Y r r ≠ 0 := right_ne_zero_of_mul_eq_one v
  have g (i j) : slope (datum K) Y H i j = 0 :=
    congrArg (fun M : Mat 1 K => M i j) h
  have a := g l l
  have b := g r r
  have c := g l r
  have f := g r l
  simp only [l,r] at z t
  simp [PrimeLift.slope,datum,l,r,Matrix.J,Matrix.mul_apply,z,t] at a b c f
  have x : H l r = 0 :=
    (mul_eq_zero.mp (show (2:K)*H l r=0 by unfold l r; linear_combination -b-a)).resolve_left two
  have y : H r l = 0 := by
    have u : 2*Y r r*H r l=0 := by unfold l r at x ⊢; linear_combination -b-2*Y (.inl 0) (.inl 0)*x
    exact (mul_eq_zero.mp u).resolve_left (mul_ne_zero two d)
  have p : H l l * Y r r + Y l l * H r r = 0 := by
    exact (mul_eq_zero.mp (show (2:K)*_=0 by unfold l r; linear_combination c-f)).resolve_left two
  have q : (1-2*Y l l)*H l l + 2*Y r r*H r r=0 := by
    exact (mul_eq_zero.mp (show (2:K)*_=0 by unfold l r; linear_combination c+f)).resolve_left two
  have u : H l l = 0 := by
    have e₁ : (Y l l)^2*H l l=0 := by
      linear_combination -(Y l l)*q + 2*Y r r*p - 2*H l l*k +
        (Y l l - (Y l l)^2)*H l l*(three (K:=K))
    exact (mul_eq_zero.mp e₁).resolve_left (pow_ne_zero _ s)
  exact ext_one u x y (by simpa [u,s] using p)

theorem regular : Regular (datum K) := by
  intro Y e
  rw [jac_det,← isUnit_iff_ne_zero,← LinearMap.isUnit_iff_isUnit_det,
    LinearMap.isUnit_iff_ker_eq_bot,LinearMap.ker_eq_bot,injective_iff_map_eq_zero]
  exact fun H h => tangent e h

end SP03.PrimeFiber.One

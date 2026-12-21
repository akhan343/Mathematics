module
public import SP03.SmallParity

/-! Coefficient bounds for the projective chart on a pole. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Matrix HahnSeries
variable {m : ℕ} {p q : ℚ} {a b : F} {c d : ℂ} {X : Mat m F} {Z : ComplexMat m}

structure At (p : ℚ) (a : F) (c : ℂ) : Prop where
  lo : ∀ r < p, a.coeff r=0
  eq : a.coeff p=c

namespace At
theorem find (h : a≠0) : ∃ p c, At p a c ∧ c ≠ 0 :=
  ⟨a.order,_,⟨fun _ l => coeff_eq_zero_of_lt_order l,rfl⟩,mt coeff_order_eq_zero.mp h⟩

theorem zero (p : ℚ) : At p 0 0 := ⟨fun _ _ => coeff_zero,coeff_zero⟩
theorem one : At 0 1 1 := by
  rw [← HahnSeries.single_zero_one]
  exact ⟨fun _ l => coeff_single_of_ne l.ne,coeff_single_same _ _⟩
theorem par : At 1 parameter 1 :=
  ⟨fun _ l => coeff_single_of_ne l.ne,coeff_single_same _ _⟩

theorem nz (x : At p a c) (h : c≠0) : a≠0 := by
  intro z
  apply h
  rw [← x.eq,z,coeff_zero]

theorem plus (x : At p a c) (y : At p b d) : At p (a+b) (c+d) :=
  ⟨fun r l => by rw [coeff_add,x.lo r l,y.lo r l,add_zero],by rw [coeff_add,x.eq,y.eq]⟩

theorem sub (x : At p a c) (y : At p b d) : At p (a-b) (c-d) :=
  ⟨fun r l => by rw [coeff_sub,x.lo r l,y.lo r l,sub_zero],by rw [coeff_sub,x.eq,y.eq]⟩

theorem times (x : At p a c) (y : At q b d) : At (p+q) (a*b) (c*d) :=
  ⟨fun _ l => (coeff_product x.lo y.lo l.le).trans (ite_eq_right l.ne),
   by rw [coeff_product x.lo y.lo le_rfl,ite_eq_left rfl,x.eq,y.eq]⟩

theorem inverse (x : At 0 a c) (h : c≠0) : At 0 a⁻¹ c⁻¹ := by
  obtain ⟨q,d,y,k⟩ := find (inv_ne_zero (x.nz h))
  have z := x.times y
  rw [zero_add,mul_inv_cancel₀ (x.nz h)] at z
  have e : q=0 := by
    rcases lt_trichotomy q 0 with l|l|l
    · exact ((mul_ne_zero h k) (z.eq.symm.trans (one.lo _ l))).elim
    · exact l
    exact (one_ne_zero (one.eq.symm.trans (z.lo _ l))).elim
  subst q
  have u := z.eq.symm.trans one.eq
  have t : d=c⁻¹ := by field_simp; exact mul_comm _ _ |>.trans u
  rwa [← t]

theorem early (x : At p a c) (l : q<p) : At q a 0 :=
  ⟨fun r u => x.lo r (u.trans l),x.lo _ l⟩

theorem action (x : At p a c) (y : initial q X Z) :
    initial (p+q) (a • X) (c • Z) := by
  have w (i j : Idx m) : At q (X i j) (Z i j) :=
    ⟨y.1 i j,congrArg (fun M => M i j) y.2⟩
  exact ⟨fun i j => (x.times (w i j)).lo,Matrix.ext fun i j => (x.times (w i j)).eq⟩

theorem left (x : At 0 a c) (y : initial q X Z) : initial q (a • X) (c • Z) := by
  simpa only [zero_add] using x.action y

theorem right (x : At p a c) (y : initial 0 X Z) : initial p (a • X) (c • Z) := by
  simpa only [add_zero] using x.action y

theorem twice : At 2 (parameter*parameter) 1 := by
  simpa only [show (1:ℚ)+1=2 by norm_num,mul_one] using par.times par
end At
end SP03.Series.Small
end

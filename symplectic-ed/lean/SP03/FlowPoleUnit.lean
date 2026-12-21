module
public import SP03.FlowPoleCount

/-! Normalization at a denominator with constant coefficient one. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.FlowPole
open Matrix DiagonalLoss PrimeLift
set_option maxHeartbeats 2400000
variable {U X : HF} {D : M} {w : F}

theorem unit_inv (h : Lower (1/12) w) :
    1+w ≠ 0 ∧ Lower 0 (1+w)⁻¹ ∧ ((1+w)⁻¹ : F).coeff 0 = 1 := by
  have nz : 1+w ≠ 0 := by
    intro e
    have k := h 0 (by norm_num)
    rw [show w = -1 from eq_neg_of_add_eq_zero_right e] at k
    simp at k
  let u := (1+w)⁻¹
  have eq : u+w*u=1 := by rw [← one_add_mul,mul_inv_cancel₀ nz]
  have a : Lower 0 u := by
    have t : Lower u.order u := fun _ e => HahnSeries.coeff_eq_zero_of_lt_order e
    suffices 0 ≤ u.order from fun q l => t q (l.trans_le this)
    by_contra! l
    have k := congrArg (fun x : F => x.coeff u.order) eq
    rw [HahnSeries.coeff_add,(h.mul t) _ (by linarith),add_zero,
      HahnSeries.coeff_one,ite_eq_right l.ne] at k
    exact inv_ne_zero nz (HahnSeries.coeff_order_eq_zero.mp k)
  refine ⟨nz,a,?_⟩
  have k := congrArg (fun x : F => x.coeff 0) eq
  rwa [HahnSeries.coeff_add,(h.mul a) _ (by norm_num),add_zero,HahnSeries.coeff_one,ite_eq_left rfl] at k

theorem unit_div (h : Lower (1/12) w) (z : over D X) :
    over D ((1+w)⁻¹ • X) := by
  obtain ⟨_,a,e⟩ := unit_inv h
  refine ⟨fun i j => ?_,?_⟩
  · have t := a.mul (z.1 i j)
    rw [zero_add] at t
    exact t
  ext i j
  change ((1+w)⁻¹ * X i j).coeff 0 = D i j
  rw [a.const_coeff (z.1 i j),e,one_mul]
  exact congrArg (fun Y : M => Y i j) z.2

theorem clear_unit (p : ℚ) (a : Lower (1/12) w)
    (h : homogenized (tick p * (1+w)) U X = 0) :
    critical U (tick (-p) • ((1+w)⁻¹ • X)) := by
  let Z := (1+w)⁻¹ • X
  have nz := (unit_inv a).1
  have b : (tick p * (1+w)) • (tick (-p) • Z) = X := by
    ext i j : 1
    change (tick p * (1+w)) * (tick (-p) * Z i j) = X i j
    rw [mul_comm (tick p),mul_assoc]
    have k : tick p * (tick (-p) * Z i j) = Z i j :=
      congrArg (fun T : HF => T i j) (tick_cancel p Z)
    rw [k]
    change (1+w) * ((1+w)⁻¹ * X i j) = X i j
    rw [← mul_assoc,mul_inv_cancel₀ nz,one_mul]
  have t := scale_eq (tick p * (1+w)) U (tick (-p) • Z)
  rw [b,h,eq_comm] at t
  have k : eqs U (tick (-p) • Z) = 0 := by
    ext i j : 1
    have h₀ : (tick p * (1+w)) ^ 2 * eqs U (tick (-p) • Z) i j = 0 :=
      congrArg (fun A : HF => A i j) t
    exact (mul_eq_zero.mp h₀).resolve_left (pow_ne_zero _ (mul_ne_zero (tick_ne p) nz))
  obtain ⟨g⟩ := complex_model
  change critical U (tick (-p) • Z)
  rw [Series.transport g U _,Gauge.Plane.Pole.complex_equations]
  exact (eqs_map g.toRingHom _ _).symm.trans (by rw [k,map_zero])

theorem unit_seed (p : ℚ) (a : Lower (1/12) w) (x : over D X)
    (h : homogenized (tick p * (1+w)) U X = 0) :
    ∃ Y : HF, critical U Y ∧ low (-p) Y ∧ part (-p) Y=D := by
  obtain ⟨v,l⟩ := unit_div a x
  refine ⟨_,clear_unit p a h,?_,?_⟩
  · simpa only [add_zero] using tick_low (-p) v
  rw [tick_part,l]

end SP03.Series.DiagPhase.FlowPole
end

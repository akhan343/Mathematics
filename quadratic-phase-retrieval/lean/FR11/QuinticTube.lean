module
public import FR11.QuinticProduct

/-!
# The twisted product on complex quintics
-/

@[expose] public section
noncomputable section
namespace FR11.Quintic

open Complex Polynomial
open scoped ComplexConjugate

set_option maxHeartbeats 3000000

open Filter Topology
variable {c : ℂ} {s : ℝ} {x y : V}

theorem eqs (ht : x 0 * y 0 ≠ 0) (hx : x 5 = 0) (ho : out s x y = 0) :
    Eqs s (x 0*y 0) (x 1/x 0) (x 2/x 0) (x 3/x 0) (x 4/x 0) (y 1/y 0) (y 2/y 0) (y 3/y 0) (y 4/y 0) (y 5/y 0) := by
  obtain ⟨hxz,hyz⟩ := mul_ne_zero_iff.mp ht
  constructor
  · have he := congrFun ho 0
    simp [out, prod, hx] at he
    field_simp
    linear_combination he
  · have he := congrFun ho 1
    simp [out, prod, hx] at he
    field_simp
    linear_combination he
  · have he := congrFun ho 2
    simp [out, prod, hx] at he
    field_simp
    linear_combination he
  · have he := congrFun ho 3
    simp [out, prod, hx] at he
    field_simp
    linear_combination he
  · have he := congrFun ho 4
    simp [out, prod, hx] at he
    field_simp
    linear_combination he
  · have he := congrFun ho 5
    simp [out, prod, hx] at he
    field_simp
    linear_combination he
  · have he := congrFun ho 6
    simp [out, prod, hx] at he
    field_simp
    linear_combination he
  · have he := congrFun ho 7
    rw [map_mul]
    simp [out, prod, hx] at he
    field_simp
    linear_combination he
  · have he := congrFun ho 8
    simp [out, prod, hx] at he
    field_simp
    linear_combination he

def valid (c : ℂ) (p : ℝ × V × V) : Prop :=
  let x := p.2.1
  let y := p.2.2
  out p.1 x y ≠ 0 ∨ (x 0*y 0 ≠ 0 ∧ Gap c p.1 (x 0*y 0) (x 2/x 0) (x 4/x 0) (y 1/y 0) (y 2/y 0) (y 3/y 0) (y 4/y 0) (y 5/y 0))

theorem open_valid (c : ℂ) : IsOpen {p | valid c p} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨s,x,y⟩ hp
  change valid c (s,x,y) at hp
  dsimp only [valid] at hp ⊢
  have hc : Continuous (fun p : ℝ × V × V => out p.1 p.2.1 p.2.2) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [out,prod] <;> fun_prop
  rcases hp with h | ⟨ht,hg⟩
  · filter_upwards [hc.continuousAt.eventually_ne h] with p h' using .inl h'
  have hn : Continuous (fun p : ℝ × V × V => p.2.1 0 * p.2.2 0) := by fun_prop
  have hx : x 0 ≠ 0 := left_ne_zero_of_mul ht
  have hy : y 0 ≠ 0 := right_ne_zero_of_mul ht
  suffices h : ∀ᶠ p : ℝ × V × V in 𝓝 (s,x,y), Gap c p.1 (p.2.1 0*p.2.2 0) (p.2.1 2/p.2.1 0) (p.2.1 4/p.2.1 0) (p.2.2 1/p.2.2 0) (p.2.2 2/p.2.2 0) (p.2.2 3/p.2.2 0) (p.2.2 4/p.2.2 0) (p.2.2 5/p.2.2 0) by
    filter_upwards [hn.continuousAt.eventually_ne ht,h] with p ha hb using .inr ⟨ha,hb⟩
  rcases hg with ha | ⟨ha,hb⟩
  · let D := fun p : ℝ × V × V =>
      sep c p.1 (p.2.1 0*p.2.2 0) (p.2.1 2/p.2.1 0) (p.2.1 4/p.2.1 0)
        (p.2.2 2/p.2.2 0) (p.2.2 4/p.2.2 0) (p.2.2 5/p.2.2 0)
    have hD : ContinuousAt D (s,x,y) := by unfold D sep; fun_prop (disch := assumption)
    filter_upwards [hD.eventually_ne ha] with p hd using .inl hd
  · let U := fun p : ℝ × V × V => minor p.1 (p.2.1 4/p.2.1 0) (p.2.2 1/p.2.2 0)
        (p.2.2 2/p.2.2 0) (p.2.2 3/p.2.2 0) (p.2.2 4/p.2.2 0) (p.2.2 5/p.2.2 0)
    let W := fun p : ℝ × V × V => (c^2 * (p.2.1 0*p.2.2 0*(p.2.1 4/p.2.1 0+p.1))).im
    have hU : ContinuousAt U (s,x,y) := by unfold U minor det3; fun_prop (disch := assumption)
    have hW : ContinuousAt W (s,x,y) := by unfold W; fun_prop (disch := assumption)
    filter_upwards [hU.eventually_ne ha,hW.eventually_ne hb] with p hu hw using .inr ⟨hu,hw⟩

end FR11.Quintic

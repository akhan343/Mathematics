module
public import MF25.Main

/-! The topological step behind the first critical-point calculation.
The order of quantifiers prevents escaping scalar parameters. -/
@[expose] public noncomputable section
namespace MF25
open Filter Topology

theorem attainment {X : Type} [TopologicalSpace X] {F G : X → ℝ}
    (cf : Continuous F) (cg : Continuous G) (pf : ∀ x, 0 ≤ F x) (pg : ∀ x, 0 ≤ G x)
    (compact : ∀ b : ℝ, IsCompact {x | G x ≤ b}) :
    (∃ x, F x = 0) ↔
      ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ x,
        u*(F x + t*G x) < t ∧ ∀ y, F x + t*G x ≤ F y + t*G y := by
  have pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  constructor
  · rintro ⟨a,ha⟩
    have cont : Continuous (fun u : ℝ => u * G a) := by fun_prop
    have small : ∀ᶠ u in 𝓝[>] (0:ℝ), u * G a < 1 :=
      ((cont.continuousAt (x:=0)).eventually
        (gt_mem_nhds (show 0 * G a < 1 by simp))).filter_mono nhdsWithin_le_nhds
    filter_upwards [small,pos] with u hu up
    filter_upwards [pos] with t tp
    obtain ⟨x,_,mn⟩ := (compact (G a)).exists_isMinOn ⟨a,show G a ≤ G a from le_rfl⟩
      (cf.add ((continuous_const (y:=t)).mul cg)).continuousOn
    have low := isMinOn_iff.mp mn a (show G a ≤ G a from le_rfl)
    change F x+t*G x ≤ F a+t*G a at low
    rw [ha,zero_add] at low
    refine ⟨x,lt_of_le_of_lt (mul_le_mul_of_nonneg_left low up.le) ?_,?_⟩
    · nlinarith [mul_lt_mul_of_pos_right hu tp]
    intro y
    by_cases good : G y ≤ G a
    · exact isMinOn_iff.mp mn y good
    linarith [mul_le_mul_of_nonneg_left (le_of_not_ge good) tp.le, pf y]
  intro h
  obtain ⟨u,hu,small⟩ := (pos.and h).exists
  have box : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ x, G x ≤ 1/u ∧ u * F x < t := by
    filter_upwards [pos,small] with t ht hx
    obtain ⟨x,hx,_⟩ := hx
    have l : u * G x < 1 := by
      apply lt_of_mul_lt_mul_right _ ht.le
      nlinarith [mul_nonneg hu.le (pf x)]
    exact ⟨x,(le_div_iff₀ hu).mpr (by linarith),
      by nlinarith [mul_nonneg (mul_pos hu ht).le (pg x)]⟩
  obtain ⟨_,a,ha,_⟩ := box.exists
  obtain ⟨x,_,mn⟩ := (compact (1/u)).exists_isMinOn ⟨a,ha⟩ cf.continuousOn
  refine ⟨x,?_⟩
  by_contra ne
  have hp := mul_pos hu (lt_of_le_of_ne (pf x) (Ne.symm ne))
  have tiny : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < u * F x :=
    (gt_mem_nhds hp : ∀ᶠ t in 𝓝 (0:ℝ), t < u * F x).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,lt,y,hy,lt'⟩ := (tiny.and box).exists
  exact (lt.trans_le (mul_le_mul_of_nonneg_left (isMinOn_iff.mp mn y hy) hu.le)).not_ge lt'.le

#print axioms MF25.attainment
end MF25

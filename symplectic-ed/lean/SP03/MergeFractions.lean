module
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Partial fractions for all switches of a merged word and the telescoping formula in one tensor cell. -/
@[expose] public section
namespace SP03.Merge
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000


noncomputable section
open Finset
section Switches
variable {F ι : Type*} [Field F] [DecidableEq ι] {s : Finset ι}
variable {a : ι → F} {z : F}

/-- Reciprocal product of the variable gaps. The slopes have been factored out. -/
theorem crossings (ha : Set.InjOn a s) (hs : s.Nonempty) (hz : ∀ i ∈ s, z ≠ a i) :
    (∏ i ∈ s, (z-a i))⁻¹ =
    ∑ i ∈ s, (∏ j ∈ s.erase i, (a i-a j)⁻¹) * (z-a i)⁻¹ := by
  have h := Lagrange.eval_interpolate_not_at_node (1 : ι → F) hz
  rw [Lagrange.interpolate_one ha hs, Polynomial.eval_one, Lagrange.eval_nodal] at h
  simp only [Pi.one_apply, mul_one,Lagrange.nodalWeight] at h
  exact inv_eq_of_mul_eq_one_right h.symm

/-- Same partial fraction identity with arbitrary nonzero slopes. -/
theorem slopes (ha : Set.InjOn a s) (hs : s.Nonempty) (hz : ∀ i ∈ s, z ≠ a i)
    (v : ι → F) :
    (∏ i ∈ s, (v i * (z-a i)))⁻¹ =
    ∑ i ∈ s, (∏ j ∈ s.erase i, (v j * (a i-a j))⁻¹) * (v i * (z-a i))⁻¹ := by
  rw [prod_mul_distrib,mul_inv, crossings ha hs hz,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← prod_erase_mul _ _ hi]
  simp only [mul_inv, prod_mul_distrib, prod_inv_distrib]
  ring

end Switches

section Pivot
variable {R : Type*} [CommRing R]

/-- One marked position, with left factors before it and right factors after it. -/
def pivots : List (R × R) → R
  | [] => 0
  | v::w => (w.map Prod.snd).prod + v.1*pivots w

theorem block (l : List (R × R)) (h : R) (hw : ∀ v ∈ l, v.2-v.1=h) :
    h * pivots l = (l.map Prod.snd).prod - (l.map Prod.fst).prod := by
  induction l with
  | nil => simp [pivots]
  | cons v w ih =>
    have a := hw v (by simp)
    have b := ih fun t ht => hw t (by simp [ht])
    simp only [List.map_cons, List.prod_cons,pivots]
    rw [mul_add, mul_left_comm h v.1, b, ← a]
    ring

/-- h = 1+t(h_i+k_j) in the tensor product. This includes an empty cell. -/
theorem tied (l : List (R × R)) (t H : R) (hw : ∀ v ∈ l, v.1+v.2=H) :
    (1+t*H) * pivots (l.map fun v => (-(1+t*v.1),t*v.2)) =
      (l.map fun v => t*v.2).prod - (l.map fun v => -(1+t*v.1)).prod := by
  rw [block]
  · simp [List.map_map,Function.comp_def]
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    rw [← hw v hv]
    ring

/-- Sum of the two orientations at a switch. -/
theorem reverse_gap (T H x y : R) :
    (T-H) * (x-y) = (T-H)*x+(H-T)*y := by ring

end Pivot
end

end SP03.Merge

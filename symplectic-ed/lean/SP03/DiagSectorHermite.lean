module
public import SP03.DiagSectorTangent

/-! Hermite interpolation on the critical algebra bounds the number of singular points. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit.Diagonal
open Matrix Matching Census PrimeLift PrimeFiber Module
variable {d : I₄ → ℂ} {n : ℕ}

def Leibniz {Y : Singular d} (L : A d →ₗ[ℂ] ℂ) (x y : A d) :=
  L (x*y)=value Y.val x * L y + L x * value Y.val y

theorem kills_square (Y : Singular d) (L : A d →ₗ[ℂ] ℂ)
    (rule : ∀ x y, Leibniz (Y:=Y) L x y) {z : A d} (h : z ∈ layer d 2) : L z=0 := by
  have a : z ∈ nilradical (A d) * nilradical (A d) := by
    change z ∈ (nilradical (A d))^2 at h
    rwa [sq] at h
  refine Submodule.mul_induction_on (C:=fun z => L z=0) a ?_ ?_
  · intro x u y v
    have q := rule x y
    unfold Leibniz at q
    rw [q,((mem_nilradical.mp u).map (value Y.val)).eq_zero,
      ((mem_nilradical.mp v).map (value Y.val)).eq_zero,zero_mul,mul_zero,add_zero]
  intro x y u v
  rw [map_add,u,v,add_zero]

theorem test_function (f : Finite (Fiber d)) (L : Singular d → A d →ₗ[ℂ] ℂ)
    (rule : ∀ Y x y, Leibniz (Y:=Y) (L Y) x y)
    (unit : ∀ Y, ∃ z, value Y.val z=0 ∧ L Y z=1)
    (Y : Singular d) : ∃ a : layer d 1, L Y a.val=1 ∧ ∀ Z, Z ≠ Y → L Z a.val=0 := by
  classical
  obtain ⟨z,v,u⟩ := unit Y
  obtain ⟨p,r⟩ := values_onto d f (fun B => if B=Y.val then 1 else 0)
  have t (B : Fiber d) : value B p=if B=Y.val then 1 else 0 := congrFun r B
  have k : p*p*z ∈ layer d 1 := by
    rw [← nilker]
    apply LinearMap.mem_ker.mpr
    ext B : 1
    change value B (p*p*z)=0
    rw [map_mul,map_mul,t]
    split
    · rename_i e; rw [e,v,mul_zero]
    simp
  unfold Leibniz at rule
  refine ⟨⟨_,k⟩,?_,?_⟩
  · change L Y (p*p*z)=1
    rw [rule,map_mul,t,v,u]
    simp
  intro Z h
  change L Z (p*p*z)=0
  rw [rule,rule,map_mul,t]
  simp [show Z.val≠Y.val from fun a => h (Subtype.ext a)]

theorem first_order (f : Finite (Fiber d)) :
    Nat.card (Singular d) + finrank ℂ (layer d 2) ≤ finrank ℂ (layer d 1) := by
  classical
  let := Series.Gauge.Plane.Pole.finite_length f
  let := Fintype.ofFinite (Singular d)
  choose L rule unit using (fun Y : Singular d => derivation_at Y)
  choose a one off using test_function f L rule unit
  let D := (LinearMap.pi L).comp (layer d 1).subtype
  have onto' : Function.Surjective D := by
    intro t
    refine ⟨∑ Y, t Y • a Y,?_⟩
    ext Z : 1
    rw [map_sum,Finset.sum_apply,Finset.sum_eq_single Z]
    · rw [map_smul]
      change t Z * L Z (a Z).val=t Z
      rw [one,mul_one]
    · intro Y _ n
      rw [map_smul]
      change t Y * L Z (a Y).val=0
      rw [off Y Z (Ne.symm n),mul_zero]
    simp
  have j : layer d 2 ≤ layer d 1 := by
    intro x h
    exact Ideal.pow_le_pow_right (I:=nilradical (A d)) (by decide : 1 ≤ 2) h
  let i := (Submodule.inclusion j).codRestrict (LinearMap.ker D) (fun x =>
    LinearMap.mem_ker.mpr (funext (fun Y => kills_square Y (L Y) (rule Y) x.property)))
  have inj : Function.Injective i := fun _ _ e =>
    Subtype.ext (congrArg (fun x : LinearMap.ker D => x.val.val) e)
  have w := LinearMap.finrank_le_finrank_of_injective inj
  have k := D.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto',finrank_top,finrank_pi,← Nat.card_eq_fintype_card] at k
  exact (Nat.add_le_add_left w _).trans_eq k

theorem singular_bound (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    2 * (defect d - jets d 1) + jets d 2 ≤ defect d := by
  let := Series.Gauge.Plane.Pole.finite_length f
  have a := first_order f
  rw [singular_card v f,layer_length v f (by decide : (2:ℕ) ≠ 0),
    layer_length v f (by decide : (1:ℕ) ≠ 0)] at a
  have w := residual_dim d
  rw [residual_length v f] at w
  have c := count_points v f
  have q := singular_count v f
  omega

end SP03.Triple.FourSplit.Diagonal
end

module
public import FR11.FanRange
public import FR11.FanRecursion

/-! # Isotropic directions outside a common kernel -/
@[expose] public section
noncomputable section
namespace FR11.Fan
open Module Matrix
variable {d m r t : ℕ}

theorem isotropic_bound {A : Family ℝ d m} (hA : ∀ j, (A j).IsHermitian) (h : Retrieves A)
    (T : Vec m →ₗ[ℝ] Vec t) (hT : Function.Surjective T)
    {K : Submodule ℝ (Vec d)} (hK : r ≤ finrank ℝ K)
    (hk : ∀ x, ∀ y ∈ K, T (outputs A x y) = 0)
    {z : Vec d} (hz : z ∉ K) (hz' : T (outputs A z z) = 0)
    (hd : r+2+t ≤ d) (e : ℕ) (hr : r = 2^(e+1)) : 2*r+2+t ≤ m := by
  let L : Vec d →ₗ[ℝ] Vec t :=
    { toFun := fun x => recombine A T x z
      map_add' := fun x y => recombine_add A T x y z
      map_smul' := fun a x => recombine_smul A T a x z }
  let U := K ⊔ ℝ ∙ z
  have hu : r+1 ≤ finrank ℝ U := by
    rw [Submodule.finrank_sup_span_singleton hz]
    exact Nat.add_le_add_right hK _
  have hv : r+2 ≤ finrank ℝ L.ker := by
    have ha := L.finrank_range_add_finrank_ker
    have hb := L.range.finrank_le
    rw [show finrank ℝ (Vec d) = d by simp [Vec]] at ha
    rw [show finrank ℝ (Vec t) = t by simp [Vec]] at hb
    omega
  have hs : U ≤ L.ker := by
    apply sup_le
    · intro x hx
      change recombine A T x z = 0
      rw [recombine_comm _ _ hA]
      exact hk _ _ hx
    · apply Submodule.span_le.mpr
      exact Set.singleton_subset_iff.mpr (show z ∈ L.ker from hz')
  apply combinations_bound hA h hs hu hv T hT _ e hr
  intro x hx y hy
  obtain ⟨k,hk',u,hu',rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu'
  change recombine _ _ _ _ = _
  have he : recombine A T k x = 0 := by rw [recombine_comm _ _ hA]; exact hk _ _ hk'
  rw [recombine_comm _ _ hA,recombine_add,he,zero_add,recombine_smul,recombine_comm _ _ hA,
    show recombine A T x z = 0 from hx,smul_zero]

theorem sign_change_isotropic {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    {x y : Vec d} (hx : x ⬝ᵥ (M *ᵥ x) < 0) (hy : 0 < y ⬝ᵥ (M *ᵥ y)) :
    ∃ z : Vec d, M *ᵥ z ≠ 0 ∧ z ⬝ᵥ (M *ᵥ z) = 0 := by
  let u (s : ℝ) := (1-s) • x + s • y
  let f (s : ℝ) := u s ⬝ᵥ (M *ᵥ u s)
  have hf : Continuous f := by unfold f u dotProduct mulVec; fun_prop
  have h0 : f 0 ≤ 0 := by simpa [f,u] using hx.le
  have h1 : 0 ≤ f 1 := by simpa [f,u] using hy.le
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc (zero_le_one' ℝ) hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f 0) (f 1) from ⟨h0,h1⟩)
  refine ⟨u s,?_,hs⟩
  intro h
  have he : (1-s)^2 * (x ⬝ᵥ (M *ᵥ x)) = s^2 * (y ⬝ᵥ (M *ᵥ y)) := by
    have h₁ : x ⬝ᵥ (M *ᵥ u s) = 0 := by rw [h,dotProduct_zero]
    have h₂ : y ⬝ᵥ (M *ᵥ u s) = 0 := by rw [h,dotProduct_zero]
    simp only [u,mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul,smul_eq_mul] at h₁ h₂
    rw [bilinear_symm hM y x] at h₂
    linear_combination (1-s) * h₁ - s * h₂
  by_cases h' : s = 0
  · subst s; simp at he; exact hx.ne he
  have hle := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1-s)) hx.le
  rw [he] at hle
  exact hle.not_gt (mul_pos (sq_pos_of_ne_zero h') hy)

theorem indefinite_bound {A : Family ℝ d m} (hA : ∀ j, (A j).IsHermitian) (h : Retrieves A)
    (T : Vec m →ₗ[ℝ] Vec 1) (hT : Function.Surjective T)
    {x y : Vec d} (hx : T (outputs A x x) 0 < 0) (hy : 0 < T (outputs A y y) 0)
    (hd : r+3 ≤ d) (hk : r + (combine A T 0).rank ≤ d)
    (e : ℕ) (hr : r = 2^(e+1)) : 2*r+3 ≤ m := by
  let M := combine A T 0
  have hM : M.IsHermitian := matrices_hermitian (recombine_comm A T hA) 0
  rw [← combine_apply A hA] at hx hy
  obtain ⟨z,hz,hz'⟩ := sign_change_isotropic hM hx hy
  have hK : r ≤ finrank ℝ M.mulVecLin.ker := by
    have hc := M.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin,finrank_pi,Fintype.card_fin] at hc
    change r + M.rank ≤ d at hk
    omega
  apply isotropic_bound hA h T hT hK _ (show z ∉ M.mulVecLin.ker from hz) _ hd e hr
  · intro x y hy
    funext i
    rw [Subsingleton.elim i 0,← combine_apply A hA,show combine A T 0 *ᵥ y = 0 from hy,
      dotProduct_zero]
    rfl
  · funext i
    rw [Subsingleton.elim i 0,← combine_apply A hA]
    exact hz'

theorem indefinite_three_seven {A : Family ℝ 7 m}
    (hA : ∀ j, (A j).IsHermitian) (h : Retrieves A)
    (T : Vec m →ₗ[ℝ] Vec 1) (hT : Function.Surjective T)
    {x y : Vec 7} (hx : T (outputs A x x) 0 < 0) (hy : 0 < T (outputs A y y) 0)
    (hk : (combine A T 0).rank ≤ 3) : 11 ≤ m :=
  indefinite_bound (r := 4) hA h T hT hx hy le_rfl (by omega) 1 rfl

#print axioms isotropic_bound
#print axioms sign_change_isotropic
#print axioms indefinite_bound
#print axioms indefinite_three_seven

end FR11.Fan

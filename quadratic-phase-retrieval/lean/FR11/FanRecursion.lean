module
public import FR11.FanRows

/-!
# A recursive bound on measurements supported on a quotient

If t independent coefficient vectors give rows killing a common r-plane
and t < m_R(d−r), at least 2r+1 further rows are needed (r a power of
two at least two, d ≥ r+2). The second factor in the rectangle has one
extra direction outside the common kernel. A collision on the quotient
provides the other extra direction in the first factor.
-/
@[expose] public section
noncomputable section
namespace FR11.Fan
open Module Matrix
variable {d m t r : ℕ}

section Linear
variable (A : Family ℝ d m) (T : Vec m →ₗ[ℝ] Vec t)

def recombine (x y : Vec d) := T (outputs A x y)

theorem recombine_comm (hA : ∀ j, (A j).IsHermitian) (x y : Vec d) :
    recombine A T x y = recombine A T y x :=
  congrArg T (funext fun j => bilinear_symm (hA j) x y)

theorem recombine_add (x y z : Vec d) : recombine A T (x+y) z = recombine A T x z + recombine A T y z := by
  unfold recombine
  rw [← map_add]
  exact congrArg T (funext fun j => add_dotProduct _ _ _)

theorem recombine_smul (a : ℝ) (x y : Vec d) : recombine A T (a • x) y = a • recombine A T x y := by
  unfold recombine
  rw [← map_smul]
  exact congrArg T (funext fun j => smul_dotProduct _ _ _)

theorem quotient_collision (hA : ∀ j, (A j).IsHermitian) (K : Submodule ℝ (Vec d))
    (ht : t < minimum ℝ (d-finrank ℝ K)) :
    ∃ z ∉ K, ∃ w ∉ K, recombine A T w z = 0 := by
  obtain ⟨W,hw⟩ := K.exists_isCompl
  have he := Submodule.finrank_add_eq_of_isCompl hw
  rw [show finrank ℝ (Vec d) = d by simp [Vec]] at he
  have hd : finrank ℝ (Vec (d-finrank ℝ K)) ≤ finrank ℝ W := by
    rw [show finrank ℝ (Vec (d-finrank ℝ K)) = d-finrank ℝ K by simp [Vec]]
    omega
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp hd
  let L := W.subtype.comp f
  have hL (x) (hx : L x ∈ K) : x = 0 := by
    have h0 := Submodule.disjoint_def.mp hw.disjoint _ hx (f x).property
    exact hf ((Subtype.ext h0).trans (map_zero f).symm)
  by_contra! hn
  let B := fun x y => recombine A T (L x) (L y)
  have hs : ∀ x y, B x y = B y x := fun x y => recombine_comm A T hA _ _
  apply Nat.not_le.mpr ht
  apply minimum_le
  refine ⟨_,matrices_hermitian hs,?_⟩
  apply matrices_retrieves hs
  · intro x y z; simp only [B,map_add,recombine_add]
  · intro a x y; simp only [B,map_smul,recombine_smul]
  · intro x y h
    by_cases hx : L x ∈ K
    · exact Or.inl (hL x hx)
    by_cases hy : L y ∈ K
    · exact Or.inr (hL y hy)
    exact False.elim (hn _ hy _ hx h)

theorem span_step (K : Submodule ℝ (Vec d)) {z : Vec d} (hz : z ∉ K)
    (hd : finrank ℝ K + 2 ≤ d) {w : Vec d} (hw : w ∉ K) (hwz : recombine A T w z = 0)
    (hk : ∀ x ∈ K, ∀ y, recombine A T x y = 0) :
    ∃ v ∉ K ⊔ ℝ ∙ z, ∃ b : Vec m,
      ∀ x ∈ (K ⊔ ℝ ∙ z) ⊔ ℝ ∙ v, recombine A T x z ∈ ℝ ∙ T b := by
  let U := K ⊔ ℝ ∙ z
  have he : ∃ v ∉ U, recombine A T z z = 0 ∨ recombine A T v z = 0 := by
    by_cases h : w ∈ U
    · obtain ⟨k,hk',u,hu,hku⟩ := Submodule.mem_sup.mp h
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
      have ha : a ≠ 0 := by
        intro ha
        rw [ha,zero_smul,add_zero] at hku
        exact hw (hku ▸ hk')
      rw [← hku,recombine_add,hk k hk' _,zero_add,recombine_smul] at hwz
      obtain ⟨v,hv⟩ := U.exists_of_finrank_lt (by
        rw [Submodule.finrank_sup_span_singleton hz,show finrank ℝ (Vec d) = d by simp [Vec]]
        omega)
      exact ⟨v,by simpa using hv 1 one_ne_zero,Or.inl ((smul_eq_zero.mp hwz).resolve_left ha)⟩
    · exact ⟨w,h,Or.inr hwz⟩
  obtain ⟨v,hv,he⟩ := he
  have hboth : ∃ b : Vec m, recombine A T z z ∈ ℝ ∙ T b ∧ recombine A T v z ∈ ℝ ∙ T b := by
    rcases he with h|h
    · exact ⟨outputs A v z,by rw [h]; exact Submodule.zero_mem _,
        Submodule.mem_span_singleton_self _⟩
    · exact ⟨outputs A z z,Submodule.mem_span_singleton_self _,by rw [h]; exact Submodule.zero_mem _⟩
  obtain ⟨b,hz',hv'⟩ := hboth
  refine ⟨v,hv,b,fun x hx => ?_⟩
  obtain ⟨u,hu,w,hw',rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨k,hk',z',hz'',rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz''
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw'
  rw [recombine_add,recombine_add,hk k hk' _,zero_add,recombine_smul,recombine_smul]
  exact Submodule.add_mem _ (Submodule.smul_mem _ a hz') (Submodule.smul_mem _ c hv')

end Linear

theorem lift_span {T : Vec m →ₗ[ℝ] Vec t} {b z : Vec m} (h : T z ∈ ℝ ∙ T b) :
    z ∈ T.ker ⊔ ℝ ∙ b := by
  obtain ⟨a,h⟩ := Submodule.mem_span_singleton.mp h
  exact Submodule.mem_sup.mpr ⟨z-a • b, by rw [LinearMap.mem_ker,map_sub,map_smul,h,sub_self],
    a • b,Submodule.mem_span_singleton.mpr ⟨a,rfl⟩,sub_add_cancel _ _⟩

theorem lift_span_dim (T : Vec m →ₗ[ℝ] Vec t) (hT : Function.Surjective T) (b : Vec m) :
    t + finrank ℝ ↥(T.ker ⊔ ℝ ∙ b) ≤ m+1 := by
  have hc := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hT,finrank_top,show finrank ℝ (Vec t) = t by simp [Vec],
    show finrank ℝ (Vec m) = m by simp [Vec]] at hc
  by_cases h : b ∈ T.ker
  · rw [sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h))]
    omega
  · rw [Submodule.finrank_sup_span_singleton h]
    omega

theorem recursive_bound {A : Family ℝ d m} (hA : ∀ j, (A j).IsHermitian) (h : Retrieves A)
    (hd : r+2 ≤ d) (hc : CommonKernel A r t) (ht : t < minimum ℝ (d-r))
    (e : ℕ) (hr : r = 2^(e+1)) : 2*r+1+t ≤ m := by
  obtain ⟨K,hK,T,hT,hk⟩ := hc
  by_cases hK' : r+1 ≤ finrank ℝ K
  · have hb := common_kernel_bound hA h hd ⟨K,hK',T,hT,hk⟩ e hr
    omega
  have he : finrank ℝ K = r := by omega
  have hk' (x) (hx : x ∈ K) (y) : recombine A T x y = 0 := by
    rw [recombine_comm _ _ hA]
    exact hk y x hx
  obtain ⟨z,hz,w,hw,hwz⟩ := quotient_collision A T hA K (by rwa [he])
  obtain ⟨v,hv,b,hb⟩ := span_step A T K hz (by rwa [he]) hw hwz hk'
  let U := K ⊔ ℝ ∙ z
  let V := U ⊔ ℝ ∙ v
  have hu : r+1 ≤ finrank ℝ U := by rw [Submodule.finrank_sup_span_singleton hz,he]
  have hV : r+2 ≤ finrank ℝ V := by rw [Submodule.finrank_sup_span_singleton hv,Submodule.finrank_sup_span_singleton hz,he]
  have ht' : ∀ x ∈ V, ∀ y ∈ U, outputs A x y ∈ T.ker ⊔ ℝ ∙ b := by
    intro x hx y hy
    obtain ⟨k,hh,u,hu',rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu'
    apply lift_span
    change recombine _ _ _ _ ∈ _
    rw [recombine_comm _ _ hA,recombine_add,hk' k hh,zero_add,recombine_smul,recombine_comm _ _ hA]
    exact Submodule.smul_mem _ a (hb x hx)
  have h₁ := subspace_bound hA h le_sup_left hu hV ht' e hr
  have h₂ := lift_span_dim T hT b
  omega

#print axioms quotient_collision
#print axioms recursive_bound

end FR11.Fan

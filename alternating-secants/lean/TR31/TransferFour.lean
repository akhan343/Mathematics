module

public import TR31.TransferPairSeed
public import TR31.TransferJoin

/-!
# An exact transfer of four columns

The repeated entry in the triple denotes the first tangent twice and has no
effect on the sums. The two distinct frames have a common subspace of
codimension two before displacing one vector in the second frame.
-/

@[expose] public section
noncomputable section
namespace TR31.Transfer.Pair
open Module exteriorPower
variable {p n : ℕ} {x : Three (p+1) n} {U : Submodule ℂ (⋀[ℂ]^(p+1) (V n))}

theorem cofactors_eq (h : Pair x U) :
    cofactors (common x) =
    (radial x).map (inside (p+1) n) ⊔ (cofactors x).map (front p n) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (common_cofactors x)
  rw [sum_rank,h.rad,h.cof,h.common_step.cof]
  omega

theorem separate (h : Pair x U) :
    Disjoint (cofactors (common x)) (U.map (inside (p+1) n)) := by
  rw [Submodule.disjoint_def,h.cofactors_eq]
  rintro _ hx ⟨v,hv,rfl⟩
  obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,_,rfl⟩,he⟩ := Submodule.mem_sup.mp hx
  have hp := congrArg (forget (p+1) n) he
  rw [map_add,← LinearMap.comp_apply,forget_inside,← LinearMap.comp_apply,forget_front,
    ← LinearMap.comp_apply,forget_inside,LinearMap.id_apply,LinearMap.id_apply,
    LinearMap.zero_apply,add_zero] at hp
  by_cases hz : v = 0
  · rw [hz,map_zero]
  exact ((h.shared v hv hz).2.2 (hp ▸ ha)).elim

def enlarged (x : Three (p+1) n) (U : Submodule ℂ (⋀[ℂ]^(p+1) (V n))) :=
  cofactors (common x) ⊔ U.map (inside (p+1) n)

theorem enlargement (h : Pair x U) : finrank ℂ (enlarged x U) = 2*(p+2)+4 := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq (cofactors (common x))
    (U.map (inside (p+1) n))
  rw [h.separate.eq_bot,h.common_step.cof,
    ← (Submodule.equivMapOfInjective _ inside_inj U).finrank_eq,h.dim] at he
  rw [show p+1+1=p+2 by omega] at he
  simp at he
  exact he

theorem cut (h : Pair x U) {t : ℂ} (ht : t ≠ 0) :
    tangent (common x) ≤ (tangent (shift x t)).map (forget (p+2) (n+1)) ∧
    (enlarged x U).map (front (p+1) (n+1)) ≤ tangent (shift x t) := by
  refine ⟨projected _ _,?_⟩
  rw [enlarged,Submodule.map_sup]
  refine sup_le (normal x t) ?_
  rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
  by_cases hz : v = 0
  · rw [hz,map_zero,map_zero]
    exact Submodule.zero_mem _
  exact (h.shared v hv hz).transfer ht

theorem shift_same (h : Pair x U) (t : ℂ) : shift x t 1 = shift x t 0 := by
  simp [shift,h.same]

theorem shift_indep (h : Pair x U) (t : ℂ) (i : Fin 3) :
    LinearIndependent ℂ (shift x t i) := by
  apply LinearIndependent.of_comp (tail (n+1))
  rw [shift_tail]
  exact h.common_step.indep i

theorem split (h : Pair x U) {t : ℂ} (ht : t ≠ 0) :
    (tangent (shift x t)).map (forget (p+2) (n+1)) = tangent (common x) ∧
    tangent (shift x t) ⊓ LinearMap.ker (forget (p+2) (n+1)) =
      (enlarged x U).map (front (p+1) (n+1)) ∧
    finrank ℂ (tangent (shift x t)) = 2*((p+2)*(n-p)+1) := by
  have hn := h.le
  have hd : finrank ℂ (tangent (common x)) + finrank ℂ (enlarged x U) =
      2*((p+2)*(n-p)+1) := by
    rw [h.enlargement,show n-p=n+1-(p+2)+1 by omega,mul_add (p+2),mul_one]
    have : finrank ℂ (tangent (common x)) + 4 = 2*((p+2)*(n+1-(p+2))+1) := h.common_step.tan
    omega
  rw [← hd]
  refine projection_exact _ _ _ _ _ front_inj forget_front (h.cut ht).1 (h.cut ht).2 ?_
  rw [hd]
  have hu := tan_bound (U := ⊥) (h.shift_same t) (h.shift_indep t) (by
    intro v hv he
    rw [Submodule.mem_bot] at hv
    exact False.elim (he hv))
  rw [show n+2-(p+2)=n-p by omega] at hu
  exact (Nat.le_add_right _ _).trans hu

theorem exists_pair (k d : ℕ) (hk : 1 ≤ k) (hd : 2 ≤ d) :
    ∃ (x : Three (k+1) (k+1+d)) (U : Submodule ℂ (⋀[ℂ]^(k+1) (V (k+1+d)))), Pair x U := by
  induction k, hk using Nat.le_induction with
  | base =>
    induction d, hd using Nat.le_induction with
    | base => exact ⟨seed,mixed,initial⟩
    | succ d _ ih =>
      obtain ⟨x,U,h⟩ := ih
      exact ⟨_,_,h.extra_step⟩
  | succ k _ ih =>
    rw [show k+1+1+d=k+1+d+1 by omega]
    obtain ⟨x,U,h⟩ := ih
    exact ⟨_,_,h.common_step⟩

/-- Parameterization p=k+2, q=d+1. Only the second distinct frame moves.
The transfer gains four independent directions in the kernel of projection. -/
theorem rank_four (k d : ℕ) (hk : 1 ≤ k) (hd : 2 ≤ d) :
    ∃ (x : Three (k+1) (k+1+d)) (U : Submodule ℂ (⋀[ℂ]^(k+1) (V (k+1+d)))),
      Pair x U ∧
      finrank ℂ (tangent (common x)) + 4 = 2*((k+2)*d+1) ∧
      finrank ℂ (enlarged x U) = 2*(k+2)+4 ∧
      ∀ t : ℂ, t ≠ 0 → shift x t 1 = shift x t 0 ∧
        (tangent (shift x t)).map (forget (k+2) (k+1+d+1)) = tangent (common x) ∧
        tangent (shift x t) ⊓ LinearMap.ker (forget (k+2) (k+1+d+1)) =
          (enlarged x U).map (front (k+1) (k+1+d+1)) ∧
        finrank ℂ (tangent (shift x t)) = 2*((k+2)*(d+1)+1) := by
  obtain ⟨x,U,h⟩ := exists_pair k d hk hd
  refine ⟨x,U,h,?_,h.enlargement,fun t ht => ⟨h.shift_same t,?_⟩⟩
  · have ht := h.common_step.tan
    rwa [show k+1+d+1-(k+1+1)=d by omega] at ht
  · have hu := h.split ht
    rwa [show k+1+d-k=d+1 by omega] at hu

#print axioms split
#print axioms rank_four
end TR31.Transfer.Pair

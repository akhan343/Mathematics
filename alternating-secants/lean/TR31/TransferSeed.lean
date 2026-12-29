module

public import TR31.GeometryOverlap
public import TR31.Small

/-!
# A relation at a complementary pair and its diagonal

Use the difference of the two simultaneous variations at the diagonal.
Two mixed minors distinguish this vector from all three radial vectors.
The rank tests use only determinant evaluations and right inverses modulo 251.
-/

@[expose] public section
noncomputable section
namespace TR31.Transfer
open Module exteriorPower

abbrev V (n : ℕ) := Fin n → ℂ
abbrev Three (p n : ℕ) := Fin 3 → Fin p → V n
variable {p n : ℕ}

def tangent (x : Three p n) := ⨆ i, wedgeTangent ℂ (x i)
def radial (x : Three p n) :=
  Submodule.span ℂ (Set.range fun i => ιMulti ℂ p (x i))

def cofactors (x : Three (p+1) n) :=
  Submodule.span ℂ (Set.range fun z : Fin 3 × Fin (p+1) =>
    ιMulti ℂ p (x z.1 ∘ z.2.succAbove))

def added (x : Three p n) :=
  Submodule.span ℂ (Set.range fun z : Fin 3 × V n =>
    ιMulti ℂ (p+1) (Fin.cons z.2 (x z.1)))

def Shared (x : Three p n) (v : ⋀[ℂ]^p (V n)) : Prop :=
  v ∈ wedgeTangent ℂ (x 2) ∧
  v ∈ (⨆ i : Fin 2, wedgeTangent ℂ (x i.castSucc)) ∧ v ∉ radial x

structure Good (x : Three (p+1) n) (v : ⋀[ℂ]^(p+1) (V n)) : Prop where
  le : p+1 ≤ n
  indep : ∀ i, LinearIndependent ℂ (x i)
  shared : Shared x v
  rad : finrank ℂ (radial x) = 3
  cof : finrank ℂ (cofactors x) = 3*(p+1)
  add : 3*(n-(p+1)) ≤ finrank ℂ (added x)
  tan : finrank ℂ (tangent x) + 1 = 3*((p+1)*(n-(p+1))+1)

/-- Frames in the first summand, the second summand and the diagonal. -/
def baseInt (i : Fin 3) (l : Fin 4) (j : Fin 8) : ℤ :=
  if j.val = l.val then (if i = 1 then 0 else 1)
  else if j.val = l.val + 4 then (if i = 0 then 0 else 1) else 0

def base : Three 4 8 := fun i l j => (baseInt i l j : ℂ)

theorem base_sum (l) : (∑ i : Fin 2, base i.castSucc l) = base 2 l := by
  rw [Fin.sum_univ_two]
  funext j
  simp only [Pi.add_apply, base, ← Int.cast_add]
  congr 1
  exact (by decide : ∀ l j, baseInt 0 l j + baseInt 1 l j = baseInt 2 l j) l j

theorem base_li (i) : LinearIndependent ℂ (base i) := by
  let z (i : Fin 3) (l : Fin 4) : Fin 8 :=
    ⟨if i = 1 then l.val + 4 else l.val, by split <;> omega⟩
  have h : ∀ i l j, baseInt i j (z i l) = if l = j then 1 else 0 := by
    unfold z
    decide
  apply LinearIndependent.of_pairwise_dual_eq_zero_one _ (fun l => LinearMap.proj (z i l))
  · intro l j hj
    simp [base,h,hj]
  · intro l
    simp [base,h]

def relation : ⋀[ℂ]^4 (V 8) :=
  variation ℂ (base 2) (base 0) - variation ℂ (base 2) (base 1)

private def query (j : Fin 4) : Fin 8 := if j.val < 3 then ⟨j.val,by omega⟩ else 7
private def query' (j : Fin 4) : Fin 8 := if j.val < 2 then ⟨j.val,by omega⟩ else ⟨j.val+4,by omega⟩

private def detector : Module.Dual ℂ (⋀[ℂ]^4 (V 8)) :=
  alternatingMapToDual ℂ (V 8) 4 (fun j => LinearMap.proj (query j)) -
  alternatingMapToDual ℂ (V 8) 4 (fun j => LinearMap.proj (query' j))

private def evalInt (x : Fin 4 → Fin 8 → ℤ) :=
  Small.d4 (.of fun i j => x i (query j)) - Small.d4 (.of fun i j => x i (query' j))

private theorem detector_eval (x : Fin 4 → Fin 8 → ℤ) :
    detector (ιMulti ℂ 4 fun i j => (x i j : ℂ)) = (evalInt x : ℂ) := by
  unfold detector evalInt
  rw [LinearMap.sub_apply,alternatingMapToDual_apply_ιMulti,alternatingMapToDual_apply_ιMulti,
    Small.d4_correct,Small.d4_correct,Int.cast_sub]
  simp only [LinearMap.proj_apply]
  change _ = Int.castRingHom ℂ _ - Int.castRingHom ℂ _
  rw [RingHom.map_det,RingHom.map_det]
  rfl

private theorem detector_var (i : Fin 3) :
    detector (variation ℂ (base 2) (base i)) =
      ∑ l, (evalInt (Function.update (baseInt 2) l (baseInt i l)) : ℂ) := by
  simp only [variation,map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [← detector_eval]
  congr 2
  funext a b
  by_cases h : a = l <;> simp [h,base]

theorem shared_base : Shared base relation := by
  refine ⟨Submodule.sub_mem _ (variation_mem _ _) (variation_mem _ _),?_,?_⟩
  · have h := block_difference_mem (fun i : Fin 2 => base i.castSucc)
      (fun i : Fin 2 => base i.castSucc) 0 1
      (fun i j => Submodule.subset_span ⟨j,rfl⟩) balancedOrAlmost42
    simp only [base_sum] at h
    exact h
  · have hr : radial base ≤ LinearMap.ker detector := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply LinearMap.mem_ker.mpr
      have h : ∀ i, evalInt (baseInt i) = 0 := by decide +kernel
      exact (detector_eval (baseInt i)).trans (by rw [h,Int.cast_zero])
    intro h
    have h' := LinearMap.mem_ker.mp (hr h)
    have he : ∀ i l, evalInt (Function.update (baseInt 2) l (baseInt i l)) =
        (if i = 2 then 0 else if l = 2 then (if i = 0 then 1 else -1) else 0) := by
      decide +kernel
    rw [relation,map_sub,detector_var,detector_var] at h'
    norm_num [he,Fin.sum_univ_four] at h'

end TR31.Transfer

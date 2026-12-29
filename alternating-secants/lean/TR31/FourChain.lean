module

public import TR31.FourChainSeed
public import TR31.OrbitNested

/-!
# Iterating the projection of a tilted triple of four-planes

Insert a fresh unused coordinate after the displacement axis.
The kernel group therefore still occupies only the original eight
coordinates. The projected group gains the twelve cofactor directions.
-/
@[expose] public section
noncomputable section
namespace TR31.Transfer
open Module exteriorPower
open Orbit (Space Nested Pure move)
namespace Four
variable {p n : ℕ}

def insertAxis (n : ℕ) : V (n+1) →ₗ[ℂ] V (n+2) where
  toFun x := Fin.cons (x 0) (inc n (tail n x))
  map_add' := by intro a b; funext j; cases j using Fin.cases <;> simp
  map_smul' := by intro a b; funext j; cases j using Fin.cases <;> simp

def insertTriple (z : Three p (n+1)) : Three p (n+2) :=
  fun i => insertAxis n ∘ z i

theorem insert_front :
    (exteriorPower.map (p+1) (insertAxis n)).comp (front p n) =
      (front p (n+1)).comp (inside p n) := by
  apply LinearMap.ext_on (ιMulti_span ℂ p (V n))
  rintro _ ⟨u,rfl⟩
  rw [LinearMap.comp_apply,front_apply,map_apply_ιMulti,LinearMap.comp_apply,inside_apply,
    front_apply]
  apply congrArg (ιMulti ℂ (p+1))
  funext j
  cases j using Fin.cases with
  | zero =>
    funext a
    cases a using Fin.cases with
    | zero => rfl
    | succ i =>
      change inc n 0 i = 0
      simp
  | succ j => rfl

theorem insert_map (z : Three p (n+1)) :
    (tangent z).map (exteriorPower.map p (insertAxis n)) ≤ tangent (insertTriple z) := by
  rw [tangent,Submodule.map_iSup]
  apply iSup_mono
  intro i
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨l,y⟩,rfl⟩
  apply Submodule.mem_comap.mpr
  rw [map_apply_ιMulti]
  apply Submodule.subset_span
  refine ⟨(l,insertAxis n y),?_⟩
  apply congrArg (ιMulti ℂ p)
  funext j
  by_cases h : j = l <;> simp [h,insertTriple]

theorem insert_kernel {z : Three (p+1) (n+1)} {Y : Space p n}
    (hY : Y.map (front p n) ≤ tangent z) :
    (Y.map (inside p n)).map (front p (n+1)) ≤ tangent (insertTriple z) := by
  rw [← Submodule.map_comp,← insert_front,Submodule.map_comp]
  exact (Submodule.map_mono hY).trans (insert_map z)

theorem insert_tail {z : Three p (n+1)} {x : Three p n}
    (hz : ∀ i, tail n ∘ z i = x i) :
    ∀ i, tail (n+1) ∘ insertTriple z i = extra x i := by
  intro i
  rw [extra,← hz]
  rfl

theorem tangent_tail {z : Three p (n+1)} {x : Three p n}
    (hz : ∀ i, tail n ∘ z i = x i) :
    tangent x ≤ (tangent z).map (forget p n) := by
  apply iSup_le
  intro i
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨l,u⟩,rfl⟩
  let y := Function.update (z i) l (inc n u)
  refine ⟨ιMulti ℂ _ y,Submodule.mem_iSup_of_mem i (Submodule.subset_span
    ⟨(l,inc n u),rfl⟩),?_⟩
  rw [forget,map_apply_ιMulti]
  apply congrArg (ιMulti ℂ p)
  funext j
  by_cases hj : j = l
  · simp [hj,y]
  · simp only [y, Function.comp_apply, Function.update_of_ne hj]
    exact congrFun (hz i) j

theorem nested_extra {x : Three 4 n} {v} (h : Good x v)
    (hx : Nested 3 (tangent x)) : Nested 3 (tangent (extra x)) := by
  refine .extra (LinearEquiv.refl ℂ _) hx ?_ h.cof ?_ ?_
  · have ht := h.extra_step.tan
    unfold Large.cluster
    omega
  · rw [Orbit.move_one]
    exact le_sup_left.trans (extra_tangent x)
  · rw [Orbit.move_one]
    exact le_sup_right.trans (extra_tangent x)

theorem exists_triple (n : ℕ) (hn : 8 ≤ n) :
    ∃ (x : Three 4 n) (v : ⋀[ℂ]^4 (V n)) (z : Three 4 (n+1)) (Y : Space 3 n),
      Good x v ∧ Nested 3 (tangent x) ∧ (∀ i, tail n ∘ z i = x i) ∧
      Y.map (front 3 n) ≤ tangent z ∧ finrank ℂ Y = 13 := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨base,relation,shifted,augmented base gain,base_good,.base rfl ?_,
      fun i => slide_tail _ _,kernel,kernel_rank⟩
    have ht := base_good.tan
    unfold Large.cluster
    omega
  | succ n _ ih =>
    obtain ⟨x,v,z,Y,hx,ht,hz,hY,hY'⟩ := ih
    refine ⟨extra x,_,insertTriple z,Y.map (inside 3 n),hx.extra_step,nested_extra hx ht,
      insert_tail hz,insert_kernel hY,?_⟩
    rwa [← (Submodule.equivMapOfInjective _ inside_inj Y).finrank_eq]

end Four

theorem four_chain : FourNeeds := by
  intro q hq
  obtain ⟨x,v,z,Y,hx,ht,hz,hY,hY'⟩ := Four.exists_triple (q+2) (by omega)
  refine ⟨Four.insertTriple z,tangent (extra x),Y.map (inside 3 (q+2)),
    Four.tangent_tail (Four.insert_tail hz),Four.insert_kernel hY,Four.nested_extra hx ht,
    LinearEquiv.refl ℂ _,?_⟩
  rw [Orbit.move_one]
  exact ⟨Y,⊥,le_rfl,by simp,hY',by simp⟩

#print axioms four_chain
end TR31.Transfer

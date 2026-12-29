module

public import TR31.TransferJoin

/-!
# A rank-one transfer in exterior degree four

Move just the first diagonal vector in the complementary triple. The
old relation gains an extra normal term, the variation of the last
three diagonal vectors under opposite scalings. Two mixed minors
annihilate the cofactor span in their difference, but detect that term.
-/
@[expose] public section
noncomputable section
namespace TR31.Transfer.Four
open Module exteriorPower

def gain : ⋀[ℂ]^3 (V 8) :=
  variation ℂ (Fin.tail (base 2)) (Fin.tail (base 0)) -
    variation ℂ (Fin.tail (base 2)) (Fin.tail (base 1))

private def q : Fin 3 → Fin 8 := ![1,2,7]
private def q' : Fin 3 → Fin 8 := ![1,6,7]

private def detector : Module.Dual ℂ (⋀[ℂ]^3 (V 8)) :=
  alternatingMapToDual ℂ (V 8) 3 (fun j => LinearMap.proj (q j)) -
  alternatingMapToDual ℂ (V 8) 3 (fun j => LinearMap.proj (q' j))

private def evalInt (x : Fin 3 → Fin 8 → ℤ) :=
  Small.d3 (.of fun i j => x i (q j)) - Small.d3 (.of fun i j => x i (q' j))

private theorem detector_eval (x : Fin 3 → Fin 8 → ℤ) :
    detector (ιMulti ℂ 3 fun i j => (x i j : ℂ)) = (evalInt x : ℂ) := by
  unfold detector evalInt
  rw [LinearMap.sub_apply,alternatingMapToDual_apply_ιMulti,alternatingMapToDual_apply_ιMulti,
    show ∀ A, Small.d3 A = A.det from fun A => (Matrix.det_fin_three A).symm,
    show ∀ A, Small.d3 A = A.det from fun A => (Matrix.det_fin_three A).symm,Int.cast_sub]
  simp only [LinearMap.proj_apply]
  change _ = Int.castRingHom ℂ _ - Int.castRingHom ℂ _
  rw [RingHom.map_det,RingHom.map_det]
  rfl

private theorem detector_var (i : Fin 3) :
    detector (variation ℂ (Fin.tail (base 2)) (Fin.tail (base i))) =
      ∑ l, (evalInt (Function.update (Fin.tail (baseInt 2)) l (baseInt i l.succ)) : ℂ) := by
  simp only [variation,map_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [← detector_eval]
  congr 2
  funext a b
  by_cases h : a = l <;> simp [h,base,Fin.tail]

theorem gain_new : gain ∉ cofactors base := by
  have hr : cofactors base ≤ LinearMap.ker detector := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,l⟩,rfl⟩
    apply LinearMap.mem_ker.mpr
    have h : ∀ i (l : Fin 4), evalInt (baseInt i ∘ l.succAbove) = 0 := by decide +kernel
    exact (detector_eval (baseInt i ∘ l.succAbove)).trans (by rw [h,Int.cast_zero])
  intro h
  have h' := LinearMap.mem_ker.mp (hr h)
  have he : ∀ i (l : Fin 3), evalInt (Function.update (Fin.tail (baseInt 2)) l (baseInt i l.succ)) =
      (if i = 2 then 0 else if l = 1 then (if i = 0 then 1 else -1) else 0) := by
    decide +kernel
  rw [gain,map_sub,detector_var,detector_var] at h'
  norm_num [he,Fin.sum_univ_three] at h'

theorem kernel_rank : finrank ℂ (augmented base gain) = 13 := by
  unfold augmented
  rw [plus_one gain_new,base_good.cof]


variable {p n : ℕ}

def slide (u : Fin (p+1) → V n) (t : ℂ) : Fin (p+1) → V (n+1) :=
  Fin.cons (inc n (u 0) + t • e n) (inc n ∘ Fin.tail u)

theorem slide_zero (u : Fin (p+1) → V n) : slide u 0 = inc n ∘ u := by
  funext j
  cases j using Fin.cases <;> simp [slide, Fin.tail]

theorem slide_tail (u : Fin (p+1) → V n) (t : ℂ) : tail n ∘ slide u t = u := by
  funext j
  cases j using Fin.cases <;> simp [slide, Fin.tail]

private theorem change (x : Fin p → V (n+1)) (a : V (n+1)) (t : ℂ) :
    ιMulti ℂ (p+2) (Fin.cons (e n) (Fin.cons (a + t • e n) x)) =
    ιMulti ℂ (p+2) (Fin.cons (e n) (Fin.cons a x)) := by
  have h : ιMulti ℂ (p+2) (Fin.cons (e n) (Fin.cons (e n) x)) = 0 :=
    AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := Fin.succ 0)
      rfl (Fin.succ_ne_zero _).symm
  simp only [← prepend_apply] at h ⊢
  rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,h,
    smul_zero,add_zero]

theorem cofactor_mem (u : Fin (p+2) → V n) (t : ℂ) (l : Fin (p+2)) :
    front (p+1) n (ιMulti ℂ (p+1) (u ∘ l.succAbove)) ∈ wedgeTangent ℂ (slide u t) := by
  rw [front_apply]
  have h : ιMulti ℂ (p+2) (Fin.cons (e n) (slide u t ∘ l.succAbove)) ∈
      wedgeTangent ℂ (slide u t) := by
    apply mem_wedgeTangent_of_almost _ _ 0
    intro j hj
    obtain ⟨a,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    exact Submodule.subset_span ⟨l.succAbove a,rfl⟩
  rw [← Function.comp_assoc,← slide_zero]
  cases l using Fin.cases with
  | zero =>
    simp only [slide,Fin.succAbove_zero,Fin.cons_comp_succ] at h ⊢
    exact h
  | succ l =>
    rw [slide,Fin.cons_comp_succ_succAbove,change] at h
    rw [slide,slide,Fin.cons_comp_succ_succAbove,zero_smul,add_zero]
    exact h

theorem variation_slide (u v : Fin (p+1) → V n) :
    variation ℂ (slide u 1) (inc n ∘ v) =
    inside (p+1) n (variation ℂ u v) + front p n (variation ℂ (Fin.tail u) (Fin.tail v)) := by
  unfold variation
  rw [map_sum,map_sum,Fin.sum_univ_succ,Fin.sum_univ_succ,
      add_assoc,← Finset.sum_add_distrib]
  congr 1
  · rw [inside_apply]
    apply congrArg (ιMulti ℂ (p+1))
    funext i
    cases i using Fin.cases <;> simp [slide,Fin.tail]
  apply Finset.sum_congr rfl
  intro i _
  let a := Function.update (Fin.tail u) i (Fin.tail v i)
  have hv : Function.update u i.succ (v i.succ) = Fin.cons (u 0) a := by
    funext j
    cases j using Fin.cases with
    | zero => simp [(Fin.succ_ne_zero i).symm]
    | succ j => by_cases he : j = i <;> simp [he,a,Fin.tail]
  have hw : Function.update (slide u 1) i.succ ((inc n ∘ v) i.succ) =
      Fin.cons (inc n (u 0) + e n) (inc n ∘ a) := by
    funext j
    cases j using Fin.cases with
    | zero => simp [slide,(Fin.succ_ne_zero i).symm]
    | succ j => by_cases he : j = i <;> simp [he,a,slide,Fin.tail]
  have hx : inc n ∘ Fin.cons (u 0) a = Fin.cons (inc n (u 0)) (inc n ∘ a) := by
    funext j
    cases j using Fin.cases <;> rfl
  rw [hw,hv,inside_apply,hx,front_apply,← prepend_apply,map_add,LinearMap.add_apply,
    prepend_apply,prepend_apply]


def shifted : Three 4 9 := fun i => slide (base i) (if i = 2 then 1 else 0)

theorem gain_mem : front 3 8 gain ∈ tangent shifted := by
  have hm : (⨆ i : Fin 2, wedgeTangent ℂ (base i.castSucc)).map (inside 4 8) ≤
      tangent shifted := by
    rw [Submodule.map_iSup]
    apply iSup_le
    intro i
    apply le_iSup_of_le i.castSucc
    have he : i.castSucc ≠ (2 : Fin 3) := by fin_cases i <;> decide
    rw [shifted,ite_eq_right he,slide_zero]
    exact map_tangent _
  have ho := hm (Submodule.mem_map_of_mem shared_base.2.1)
  have ht : inside 4 8 relation + front 3 8 gain ∈ tangent shifted := by
    apply Submodule.mem_iSup_of_mem 2
    rw [relation,gain,map_sub,map_sub,sub_add_sub_comm,← variation_slide,← variation_slide]
    exact Submodule.sub_mem _ (variation_mem _ _) (variation_mem _ _)
  have hr := Submodule.sub_mem _ ht ho
  rwa [add_sub_cancel_left] at hr

theorem kernel : (augmented base gain).map (front 3 8) ≤ tangent shifted := by
  rw [augmented,Submodule.map_sup]
  apply sup_le
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,l⟩,rfl⟩
    exact Submodule.mem_comap.mpr (Submodule.mem_iSup_of_mem i
      (cofactor_mem (base i) _ l))
  · rw [Submodule.map_span,Set.image_singleton,Submodule.span_singleton_le_iff_mem]
    exact gain_mem

#print axioms kernel
#print axioms kernel_rank
end TR31.Transfer.Four

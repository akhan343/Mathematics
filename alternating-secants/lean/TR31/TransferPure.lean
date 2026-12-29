module
public import TR31.TransferStandard

/-! A further coordinate cut of the two groups obtained by the triple.
Exchange the common vector and the unused coordinate before splitting. -/

@[expose] public section
noncomputable section
namespace TR31.Transfer
open Module exteriorPower Orbit
variable {p n : ℕ}

def switch (n : ℕ) : Auto (n+2) :=
  LinearEquiv.funCongrLeft ℂ ℂ (Equiv.swap 0 (Fin.succ 0))

theorem switch_e : switch n (e (n+1)) = inc (n+1) (e n) := by
  funext j
  change e (n+1) ((Equiv.swap 0 (Fin.succ 0)) j) = _
  cases j using Fin.cases with
  | zero => rw [Equiv.swap_apply_left]; rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => rw [Equiv.swap_apply_right]; rfl
    | succ a =>
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (fun h => Fin.succ_ne_zero a (Fin.succ_injective _ h))]
      rfl

theorem switch_inc (a : V n) :
    switch n (inc (n+1) (inc n a)) = inc (n+1) (inc n a) := by
  funext j
  change inc (n+1) (inc n a) ((Equiv.swap 0 (Fin.succ 0)) j) = _
  cases j using Fin.cases with
  | zero => rw [Equiv.swap_apply_left]; rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => rw [Equiv.swap_apply_right]; rfl
    | succ a =>
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (fun h => Fin.succ_ne_zero a (Fin.succ_injective _ h))]

theorem switch_frame (x : Three p n) (i) :
    switch n ∘ common (extra x) i = extra (common x) i := by
  funext j
  cases j using Fin.cases
  · exact switch_e
  · exact switch_inc _

theorem switch_inside (v : ⋀[ℂ]^p (V n)) :
    exteriorPower.map p (switch n).toLinearMap (inside p (n+1) (inside p n v)) =
      inside p (n+1) (inside p n v) := by
  have h : (switch n).toLinearMap.comp ((inc (n+1)).comp (inc n)) =
      (inc (n+1)).comp (inc n) := LinearMap.ext switch_inc
  have hh := congrArg (exteriorPower.map p) h
  simp only [exteriorPower.map_comp] at hh
  exact LinearMap.congr_fun hh v

theorem switch_tangent (x : Three p n) :
    move (switch n) (tangent (common (extra x))) = tangent (extra (common x)) := by
  unfold tangent move
  rw [Submodule.map_iSup]
  apply iSup_congr
  intro i
  rw [← switch_frame]
  exact move_tangent _ _

theorem switch_augmented (x : Three p n) (v : ⋀[ℂ]^p (V n)) :
    move (switch n) (augmented (common (extra x)) (inside p (n+1) (inside p n v))) =
      (augmented (common x) (inside p n v)).map (inside p (n+1)) := by
  unfold augmented move
  rw [Submodule.map_sup,Submodule.map_sup]
  congr 1
  · unfold cofactors
    rw [Submodule.map_span,Submodule.map_span,← Set.range_comp,← Set.range_comp]
    apply congrArg (Submodule.span ℂ)
    apply congrArg Set.range
    funext z
    rw [Function.comp_apply,Function.comp_apply,map_apply_ιMulti,inside_apply]
    apply congrArg (ιMulti ℂ p)
    funext j
    exact congrFun (switch_frame x z.1) (z.2.succAbove j)
  · rw [Submodule.map_span,Submodule.map_span,Set.image_singleton,Set.image_singleton,
      switch_inside]

variable {k d : ℕ} {x : Three (k+1) (k+1+d)} {v : ⋀[ℂ]^(k+1) (V (k+1+d))}

theorem Good.pure_left (h : Good x v) :
    ∃ g, Pure (move g (tangent (common (extra x)))) (3*((k+2)*d+1)-1) (3*(k+2)) := by
  refine ⟨switch _,?_⟩
  rw [switch_tangent]
  refine ⟨_,_,le_sup_left.trans (extra_tangent _),le_sup_right.trans (extra_tangent _),
    ?_,h.common_step.cof⟩
  have ht : finrank ℂ (tangent (common x)) + 1 = 3*((k+2)*(k+1+d+1-(k+2))+1) := h.common_step.tan
  rw [show k+1+d+1-(k+2)=d by omega] at ht
  omega

theorem Good.pure_right (h : Good x v) :
    ∃ g, Pure (move g (augmented (common (extra x))
      (inside (k+1) (k+1+d+1) (inside (k+1) (k+1+d) v)))) (3*(k+2)+1) 0 := by
  refine ⟨switch _,?_⟩
  rw [switch_augmented]
  exact ⟨_,⊥,le_rfl,by simp,h.augmentation,by simp⟩

#print axioms Good.pure_left
#print axioms Good.pure_right
end TR31.Transfer

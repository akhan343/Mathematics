module

public import TR31.GeometryFourTest

/-!
# The fourth secant of four-vectors in eight dimensions

The three tangent variations from the pairs of other frames are independent
over the generic coefficient field. Thus the fourth tangent contributes at
most fourteen new dimensions to the preceding fifty-dimensional span.
-/

public section
noncomputable section
namespace TR31

open Module MvPolynomial
namespace Four

theorem probe_generic_ne_zero : (probe (genericParam 4 8 4)).det ≠ 0 := by
  let R := MvPolynomial (Param 4 8 4) ℂ
  let a := algebraMap R (GenericField 4 8 4)
  let y : Xs R := X
  change (probe (a ∘ y)).det ≠ 0
  rw [← map_probe, ne_eq, map_eq_zero_iff a (IsFractionRing.injective _ _)]
  intro h
  obtain ⟨x,hx⟩ := exists_probe
  have he := map_probe (eval x) y
  rw [show eval x ∘ y = x from funext fun _ => eval_X _, h, map_zero] at he
  exact hx he.symm

theorem overlap_independent : LinearIndependent (GenericField 4 8 4)
    (fun i : Fin 3 => overlap (genericParam 4 8 4) (pairs i)) := by
  let L := GenericField 4 8 4
  let f : (⋀[L]^4 (V L)) →ₗ[L] (Fin 3 → L) := LinearMap.pi fun i => test L i.castSucc
  apply LinearIndependent.of_comp f
  exact Matrix.linearIndependent_cols_of_det_ne_zero probe_generic_ne_zero

end Four

theorem secRank_484_le : secRank 4 8 4 ≤ 64 := by
  let L := GenericField 4 8 4
  let x := genericParam 4 8 4
  have h : Submodule.span L (Set.range fun i : Fin 3 => Four.overlap x (Four.pairs i)) ≤
      wedgeTangent L (frame x 0) ⊓ ⨆ i : Fin 3, wedgeTangent L (frame x i.succ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Four.overlap_mem x (Four.pairs i)
  have hk := Submodule.finrank_mono h
  rw [finrank_span_eq_card Four.overlap_independent, Fintype.card_fin] at hk
  have hle : secRank 4 8 4 + 3 ≤ 17 + secRank 4 8 3 :=
    secRank_le_of_overlap (m := 3) (p := 4) (N := 8) (by decide) (by decide) hk
  have h3 := secRank_483_le
  omega

end TR31


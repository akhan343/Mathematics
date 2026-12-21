module
public import SP03.BoundaryHilbert

/-! A sufficient condition on the boundary for closure in the affine algebra. -/
@[expose] public section
noncomputable section
namespace SP03.Window.Boundary
open Module Submodule Certificate
variable {ι ρ K : Type} [Field K] [Finite ι] [Finite ρ] {p : ρ → P ι K} {d N b : ℕ}

theorem closed (lifted : N ≤ affineDim p d) (whole : total p d ≤ N+b)
    (boundary : b ≤ infinity p d) :
    Module.Finite K (Alg p) ∧ finrank K (Alg p)=N := by
  obtain ⟨B,h,w,e⟩ := representatives p d
  let V := words ι K (d+1)
  let R := rows p d
  let : Module.Finite K R := Module.Finite.iff_fg.mpr (fg_rows _)
  let : Module.Finite K V := Module.Finite.iff_fg.mpr (fg_words _)
  let : Module.Finite K B := Module.Finite.iff_fg.mpr ((fg_words _).of_le h)
  have s : B ≤ V := h.trans (increasing _ (Nat.le_succ _))
  have i := B.finrank_sup_add_finrank_inf_eq R
  rw [(w.mono_right (rows_le p d)).eq_bot,finrank_bot,add_zero] at i
  have j := Submodule.finrank_mono (sup_le_sup s (le_refl R))
  have a := split p d
  change total p d = gain V R + infinity p d at a
  rw [gain] at a
  have u : B ⊔ R = V ⊔ R :=
    Submodule.eq_of_le_of_finrank_le (sup_le_sup s le_rfl) (by omega)
  have z : V ≤ B ⊔ R := le_sup_left.trans u.ge
  obtain ⟨f⟩ := complement w (full_span h z)
  exact ⟨Module.Finite.of_surjective f.toLinearMap f.surjective,
    f.finrank_eq.symm.trans (by omega)⟩

theorem mirror (lifted : 2544 ≤ affineDim p 8) (whole : total p 8 ≤ 4064)
    (boundary : 1520 ≤ infinity p 8) :
    Module.Finite K (Alg p) ∧ finrank K (Alg p)=2544 :=
  closed lifted whole boundary

theorem symmetric (lifted : 2784 ≤ affineDim p 8) (whole : total p 8 ≤ 5008)
    (boundary : 2224 ≤ infinity p 8) :
    Module.Finite K (Alg p) ∧ finrank K (Alg p)=2784 :=
  closed lifted whole boundary

end SP03.Window.Boundary
end

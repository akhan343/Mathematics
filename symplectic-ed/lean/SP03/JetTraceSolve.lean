module
public import SP03.JetTraceReg

/-! The regular Laurent shell at a simple zero of the trace. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix JetFrame
set_option maxHeartbeats 3500000

theorem tS_tri {P T V W : M ℂ} {X : M F} {α : F} {v : ℂ}
    (p : TriM X P T V) (hd : (P 1 1).det ≠ 0)
    (a : Tri α (tAlpha P T V) (tAlpha' P T V W) v) :
    TriB (tSolvedS X α) (tS P) (tS' P T V) (tS'' P T V W) := by
  obtain ⟨U,H,i⟩ := (p 1 1).inv hd
  have b := ((TriB.blade.scale a).step.sub (p 2 1))
  simp only [smul_zero,add_zero,zero_sub] at b
  obtain ⟨B',C',h⟩ : ∃ B' C', TriB (tSolvedS X α) (tS P) B' C' :=
    ⟨_,_,b.mul i⟩
  have y := h.mul (p 1 1)
  have l : tSolvedS X α * X 1 1 = parameter • (α • k) - X 2 1 := by
    rw [tSolvedS,Matrix.mul_assoc,Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr ((p 1 1).diff.over.det.ne hd)),Matrix.mul_one]
  rw [l] at y
  obtain ⟨_,g,k'⟩ := y.unique b
  have j : B' = tS' P T V := by
    rw [tS',tA,← g,add_sub_cancel_right,Matrix.mul_assoc,mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr hd),Matrix.mul_one]
  have m : C' = tS'' P T V W := by
    rw [tS'',tA',← j,← k',show ∀ x y z : B ℂ, x+y+z-y-z=x from fun _ _ _ => by abel,
      Matrix.mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),Matrix.mul_one]
  rwa [← j,← m]

theorem tZ_tri {P T V W : M ℂ} {X : M F} {β : F}
    (p : TriM X P T V) (hd : (P 1 1).det ≠ 0)
    (a : Tri β (tBeta P T) (tBeta' P T V) (tBeta'' P T V W)) :
    TriB (tSolvedZ X β) (tZ P T) (tZ' P T V) (tZ'' P T V W) := by
  obtain ⟨U,H,i⟩ := (p 1 1).inv hd
  have b := (TriB.blade.scale a).sub (p 1 2).step
  simp only [smul_zero,add_zero,sub_zero] at b
  obtain ⟨B',C',h⟩ : ∃ B' C', TriB (tSolvedZ X β) (tZ P T) B' C' :=
    ⟨_,_,i.mul b⟩
  have y := (p 1 1).mul h
  have l : X 1 1 * tSolvedZ X β = β • k - parameter • X 1 2 := by
    rw [tSolvedZ,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr ((p 1 1).diff.over.det.ne hd)),Matrix.one_mul]
  rw [l] at y
  obtain ⟨_,g,k'⟩ := y.unique b
  have j : B' = tZ' P T V := by
    rw [tZ',← g,add_sub_cancel_left,← Matrix.mul_assoc,nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr hd),Matrix.one_mul]
  have m : C' = tZ'' P T V W := by
    rw [tZ'',← j,← k',show ∀ x y z : B ℂ, x+y+z-y-x=z from fun _ _ _ => by abel,
      ← Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),Matrix.one_mul]
  rwa [← j,← m]

theorem trace_solve (P T V W Y : M ℂ) (hd : (P 1 1).det ≠ 0) (ht : (P 1 1).trace=0)
    (ht' : (T 1 1).trace≠0) (h : tLeft P P=0) (h' : tLeft P T + tLeft T P=0) :
    ∃ S z a, RegSolve (tSweep P T V W Y) S z a parameter ∧ FixedB S ∧ FixedB z ∧ FixedB a ∧
      Diff (tS P) S (tS' P T V) ∧ Diff (tZ P T) z (tZ' P T V) ∧
      Diff (tA P T V) a (tA' P T V W) ∧ readTwo S = tS'' P T V W ∧ readTwo z = tZ'' P T V W := by
  obtain ⟨p,_⟩ := steps P T V W Y
  obtain ⟨⟨v,a⟩,b⟩ := quotients P T V W Y ht'
  have s := tS_tri p hd a
  have z := tZ_tri p hd b
  have w := (TriB.blade.scale a).diff
  simp only [smul_zero,add_zero] at w
  exact ⟨_,_,_,regular_equations P T V W Y hd ht ht' h h',s.diff.fixed,z.diff.fixed,w.fixed,
    s.diff,z.diff,w,s.two,z.two⟩

#print axioms trace_solve

end SP03.Series.JetFrame
end

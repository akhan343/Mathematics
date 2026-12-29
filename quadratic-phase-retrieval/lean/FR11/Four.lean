module
public import FR11.Boundary
public import FR11.GeneralFrame
public import FR11.GeneralPauli

/-!
# Ten is the minimum in complex dimension four

The trace of the vertical logarithmic derivative splits into the prescribed
rotation on the first eight columns and a scalar rotation on their normal
two-plane. Computing the bottom face in these coordinates rules out a
smooth completion over the contractible shell.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped ContDiff Matrix.Norms.Operator

namespace FR11.Cart

def bottomL : P →L[ℝ] P :=
  ContinuousLinearMap.id ℝ P -
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).smulRight (e 0)

theorem bottomL_apply (p : P) : bottomL p = Function.update p 0 0 := by
  funext i
  by_cases hi : i = 0
  · simp [hi, bottomL, e]
  · simp [bottomL, e, hi, Pi.single_eq_of_ne]

theorem bottomL_e {i : Fin 4} (h : i ≠ 0) : bottomL (e i) = e i := by
  simp [bottomL, e, Pi.single_eq_of_ne (Ne.symm h)]

theorem bottomL_zero (p : P) : bottomL p 0 = 0 := by simp [bottomL_apply]

theorem pd_bottom (f : P → ℝ) (hf : ContDiff ℝ ∞ f) (i : Fin 4) (hi : i ≠ 0) (p : P) :
    pd i (f ∘ bottomL) p = pd i f (bottomL p) := by
  unfold pd
  rw [fderiv_comp p (hf.differentiable (by simp) _) bottomL.differentiableAt,
    bottomL.hasFDerivAt.fderiv, ContinuousLinearMap.comp_apply, bottomL_e hi]

namespace Frame
variable (g : Frame)

def part (X : Mat) (i : Fin 4) (p : P) := trace (X * g.A i (bottomL p))

theorem smPart (X : Mat) (i : Fin 4) : ContDiff ℝ ∞ (g.part X i) :=
  smooth_tr (contDiff_const.mul ((g.smA i).comp bottomL.contDiff))

theorem pd_part (X : Mat) (i j : Fin 4) (hi : i ≠ 0) (p : P) :
    pd i (g.part X j) p = trace (X * pd i (g.A j) (bottomL p)) := by
  have h := contDiff_const (𝕜 := ℝ) (E := P) (n := ∞) (c := X)
  rw [show g.part X j = (fun q => trace (X * g.A j q)) ∘ bottomL from rfl,
    pd_bottom _ (smooth_tr (h.mul (g.smA j))) i hi, pd_trace _ (h.mul (g.smA j)),
    pd_mul i h (g.smA j)]
  simp [pd]

theorem curl (X : Mat) (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (p : P) :
    pd i (g.part X j) p - pd j (g.part X i) p =
    T X (g.A j (bottomL p)) (g.A i (bottomL p)) := by
  rw [g.pd_part X _ _ hi, g.pd_part X _ _ hj, ← trace_sub, ← mul_sub, g.mc]
  rfl

theorem perPart (X : Mat) (i j : Fin 4) (h : i = 2 ∨ i = 3) :
    ev i 1 (g.part X j) = ev i 0 (g.part X j) := by
  have hi : i ≠ 0 := by rcases h with rfl | rfl <;> decide
  apply period_ev
  intro p
  rw [part, map_add, bottomL_e hi, g.perA _ _ h, part]

theorem A_vertical (p : P) : ∃ a : ℝ, g.A 2 (bottomL p) = g.D + a • g.N := by
  obtain ⟨a, ha⟩ := g.vertical _ (bottomL_zero p)
  exact ⟨a, (g.unit _).mul_right_inj.mp ((g.mul_A 2 _).trans ha)⟩

theorem flat_rotation (i : Fin 4) (hi : i ≠ 0) :
    pd i (g.part g.N 2) = pd 2 (g.part g.N i) := by
  funext p
  obtain ⟨a, ha⟩ := g.A_vertical p
  apply sub_eq_zero.mp
  rw [g.curl _ _ _ hi (by decide), T_cyc, T_cyc, ha]
  simp [T, br, add_mul, mul_add, g.commute]

theorem vanishes_left (X : Mat) : ev 1 0 (g.part X 3) = 0 := by
  funext p
  let q := bottomL (Function.update p 1 0)
  have hl : pd 3 g.U q = 0 := g.left _ (by simp [q, bottomL_apply])
  change trace (X * ((g.U q)⁻¹ * pd 3 g.U q)) = 0
  rw [hl, mul_zero, mul_zero, trace_zero]

theorem agrees_right (X : Mat) : ev 1 1 (g.part X 3) = ev 1 1 (g.part X 2) := by
  funext p
  let q := bottomL (Function.update p 1 1)
  have hr : pd 3 g.U q = pd 2 g.U q := g.right _ (by simp [q, bottomL_apply])
  change trace (X * ((g.U q)⁻¹ * pd 3 g.U q)) = trace (X * ((g.U q)⁻¹ * pd 2 g.U q))
  rw [hr]

theorem right_trace : ev 1 1 (g.part g.D 3) = fun _ => trace (g.D * g.D) := by
  rw [g.agrees_right]
  funext p
  obtain ⟨a, ha⟩ := g.A_vertical (Function.update p 1 1)
  simp only [ev, part, ha, mul_add, mul_smul_comm, trace_add, trace_smul, g.dn,
    smul_zero, add_zero]

theorem face_formula : ev 0 0 (g.C 1 2 3) =
    pd 1 (g.part g.D 3) - pd 3 (g.part g.D 1) -
    (fun _ => (1 : ℝ)/2) * g.part g.N 2 * (pd 1 (g.part g.N 3) - pd 3 (g.part g.N 1)) := by
  funext p
  simp only [ev, ← bottomL_apply, Pi.mul_apply, Pi.sub_apply]
  rw [g.curl g.D _ _ (by decide) (by decide), g.curl g.N _ _ (by decide) (by decide),
    C, T_cyc]
  obtain ⟨a, ha⟩ := g.A_vertical p
  have hnd : trace (g.N * g.D) = 0 := by rw [trace_mul_comm, g.dn]
  simp only [T, part, ha, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, trace_add,
    hnd, trace_smul, g.nn, smul_eq_mul]
  ring

/-- A frame of the prescribed form cannot exist. -/
theorem impossible (g : Frame) : False := by
  have h := g.boundary_zero
  rw [g.face_formula] at h
  exact base_nonzero _ _ _ _ _ _ g.dd
    (g.smPart g.D 1) (g.smPart g.D 3) (g.smPart g.N 1) (g.smPart g.N 3)
    (g.smPart g.N 2) (g.flat_rotation 1 (by decide)) (g.flat_rotation 3 (by decide))
    (g.perPart _ _ _ (.inl rfl)) (g.perPart _ _ _ (.inl rfl))
    (g.perPart _ _ _ (.inr rfl)) (g.perPart _ _ _ (.inr rfl))
    (g.vanishes_left _) (g.vanishes_left _) g.right_trace (g.agrees_right _) h

end Frame
end FR11.Cart

namespace FR11

theorem no_nine_complex_four : ¬Feasible ℂ 4 9 := by
  intro hf
  obtain ⟨g⟩ := Cart.frame_of_retrieves hf
  exact g.impossible

theorem complex_four : minimum ℂ 4 = 10 := by
  have h : ¬ minimum ℂ 4 ≤ 9 := fun he => no_nine_complex_four (feasible_iff.mpr he)
  have h' := Pauli.complex_four_le
  omega

#print axioms no_nine_complex_four
#print axioms complex_four
end FR11


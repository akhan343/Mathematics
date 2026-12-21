module
public import SP03.CaseFlowBranches

/-! First-order jets in the Hahn field with an explicit order-two error. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase
open Matrix Gauge.Plane.Pole AlgBridge
set_option maxHeartbeats 1800000
abbrev HF := Mat 4 F
variable {X Y : HF} {A B H K : M}

def Jet (X : HF) (A H : M) := low 2 (X-(datum A + mono 1 H))

theorem put_mul (A B : M) : datum (A*B) = datum A * datum B :=
  map_mul (HahnSeries.C : ℂ →+* F).mapMatrix A B

theorem put_plus (A B : M) : datum (A+B) = datum A + datum B :=
  map_add (HahnSeries.C : ℂ →+* F).mapMatrix A B

theorem put_minus (A B : M) : datum (A-B) = datum A - datum B :=
  map_sub (HahnSeries.C : ℂ →+* F).mapMatrix A B

theorem put_id : datum (1 : M) = 1 :=
  map_one (HahnSeries.C : ℂ →+* F).mapMatrix

theorem step_eq (H : M) : mono 1 H = parameter • datum H := by
  ext i j : 1
  symm
  change HahnSeries.single (1:ℚ) (1:ℂ) * HahnSeries.single 0 (H i j) = _
  rw [HahnSeries.single_mul_single,add_zero,one_mul]
  rfl

section
variable {L : Type} [Field L] (s : L) (B C : Mat 4 L)
theorem scalar_plus : s • (B+C) = s • B + s • C := smul_add _ _ _
theorem scalar_minus : s • (B-C) = s • B - s • C := smul_sub _ _ _
theorem scalar_zero : s • (0 : Mat 4 L) = 0 := smul_zero _
theorem scalar_left : s • (B*C) = (s • B)*C := (Matrix.smul_mul _ _ _).symm
theorem scalar_right : s • (B*C) = B*(s • C) := (Matrix.mul_smul _ _ _).symm
end

theorem zero_low (q : ℚ) : low q (0 : HF) := low_iff.mpr fun r _ => part_zero r

theorem Jet.const (A : M) : Jet (datum A) A 0 := by
  have h : datum (0 : M) = 0 := map_zero (HahnSeries.C : ℂ →+* F).mapMatrix
  simpa only [Jet,step_eq,h,scalar_zero,add_zero,sub_self] using zero_low 2

theorem Jet.linear (A H : M) : Jet (datum A+mono 1 H) A H := by
  rw [Jet,sub_self]; exact zero_low _

theorem Jet.tr (h : Jet X A H) : Jet Xᵀ Aᵀ Hᵀ := by
  have e := low.tr h
  rw [transpose_sub,transpose_add] at e
  exact e

theorem Jet.first (h : Jet X A H) : low 1 (X-datum A) := by
  have k := (low.mono h (show (1:ℚ) ≤ 2 by norm_num)).add (mono_low 1 H)
  rwa [← sub_sub,sub_add_cancel] at k

theorem Jet.now (h : Jet X A H) : over A X := by
  have k := (h.first.mono (show (0:ℚ) ≤ 1 by norm_num)).add (datum_low A)
  rw [sub_add_cancel] at k
  refine ⟨k,?_⟩
  have t := low_iff.mp h.first 0 one_pos
  rwa [part_sub,part_data,sub_eq_zero] at t

theorem Jet.slope (h : Jet X A H) : part 1 (X-datum A) = H := by
  have e := low_iff.mp h 1 (by norm_num)
  rwa [← sub_sub,part_sub,part_mono,sub_eq_zero] at e

theorem Jet.unique (h : Jet X A H) (u : Jet X B K) : A=B ∧ H=K := by
  have t := h.now.2.symm.trans u.now.2
  subst B
  exact ⟨rfl,h.slope.symm.trans u.slope⟩

theorem Jet.add (h : Jet X A H) (u : Jet Y B K) : Jet (X+Y) (A+B) (H+K) := by
  have k := low.add h u
  unfold Jet
  rw [step_eq,put_plus,put_plus,scalar_plus,← step_eq,← step_eq]
  convert k using 1
  abel

theorem Jet.sub (h : Jet X A H) (u : Jet Y B K) : Jet (X-Y) (A-B) (H-K) := by
  have k := low.sub h u
  unfold Jet
  rw [step_eq,put_minus,put_minus,scalar_minus,← step_eq,← step_eq]
  convert k using 1
  abel

theorem Jet.mul (h : Jet X A H) (u : Jet Y B K) : Jet (X*Y) (A*B) (H*B+A*K) := by
  have q := h.first.mul u.first
  rw [one_add_one_eq_two] at q
  have k := (q.add (low.right h (datum_low B))).add (low.left (datum_low A) u)
  unfold Jet
  rw [step_eq,put_plus,put_mul,put_mul,put_mul,scalar_plus,scalar_left,scalar_right,
    ← step_eq,← step_eq]
  convert k using 1
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add]
  abel

theorem Jet.standard : Jet (std 4 F) J 0 := by rw [std_const]; exact Jet.const _

end SP03.Series.DiagPhase
end

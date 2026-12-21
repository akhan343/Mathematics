module
public import SP03.CaseFlowJet

/-! A symplectic curve with arbitrary prescribed tangent. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase
open Matrix Gauge.Plane.Pole AlgBridge
set_option maxHeartbeats 2200000

theorem small_inverse {B : HF} (b : low 1 B) :
    ∃ Z : HF, (1-B)*Z=1 ∧ low 0 Z := by
  have v (Z : HF) (r : ℚ) (l : low r Z) : part r ((1-B)*Z) = part r Z := by
    rw [Matrix.sub_mul,Matrix.one_mul,part_sub,low_iff.mp (b.mul l) r (by linarith),sub_zero]
  have i : Function.Injective (LinearMap.mulLeft F (1-B)) := by
    rw [injective_iff_map_eq_zero]
    intro Y h
    change (1-B)*Y = 0 at h
    by_contra k
    obtain ⟨r,l,t⟩ := leading k
    exact t (by rw [← v Y r l,h,part_zero])
  obtain ⟨Z,h⟩ := LinearMap.surjective_of_injective i 1
  change (1-B)*Z = 1 at h
  refine ⟨Z,h,?_⟩
  by_cases a : Z=0
  · rw [a]; exact zero_low _
  obtain ⟨r,l,t⟩ := leading a
  refine l.mono (le_of_not_gt (fun u => t ?_))
  rw [← v Z r l,h,← put_id,low_iff.mp (datum_low _) r u]

theorem jet_inverse (K : M) :
    ∃ Z : HF, (1-mono 1 K)*Z=1 ∧ Jet Z 1 K := by
  obtain ⟨Z,h,k⟩ := small_inverse (mono_low 1 K)
  refine ⟨Z,h,?_⟩
  rw [Matrix.sub_mul,Matrix.one_mul] at h
  have e : Z - 1 = mono 1 K * Z := by rw [← h]; abel
  have l : low 1 (Z-1) := by rw [e]; exact (mono_low 1 K).right k
  have t := (mono_low 1 K).mul l
  rw [one_add_one_eq_two,Matrix.mul_sub,Matrix.mul_one] at t
  rwa [Jet,put_id,← sub_sub,e]

theorem cayley_sp {B Z : HF} (b : lie B) (h : (1-B)*Z=1) : Sp ((1+B)*Z) := by
  have k : (1+B)ᵀ*std 4 F*(1+B) = (1-B)ᵀ*std 4 F*(1-B) := by
    have l := eq_neg_of_add_eq_zero_left b
    simp only [transpose_add,transpose_one,transpose_sub,Matrix.add_mul,Matrix.sub_mul,
      Matrix.one_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_one,l]
    abel
  unfold Sp
  rw [transpose_mul,Matrix.mul_assoc Zᵀ,← Matrix.mul_assoc _ (1+B) Z,
    Matrix.mul_assoc Zᵀ,k,← Matrix.mul_assoc Zᵀ,← Matrix.mul_assoc Zᵀ,
    ← transpose_mul,h,transpose_one,Matrix.one_mul,Matrix.mul_assoc,h,Matrix.mul_one]

theorem put_sp {A : M} (a : Sp A) : Sp (datum A) := by
  change datum Aᵀ * std 4 F * datum A = _
  rw [std_const,← put_mul,← put_mul,show Aᵀ*J*A=J from a]

theorem curve {H : M} (h : lie H) : ∃ Y : HF, Sp Y ∧ Jet Y 1 H := by
  let K := (2:ℂ)⁻¹ • H
  have k : lie K := by
    rw [lie,show K = (2:ℂ)⁻¹ • H from rfl,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,
      ← smul_add,show Hᵀ * std 4 ℂ + std 4 ℂ * H = 0 from h,smul_zero]
  have b : lie (mono 1 K) := by
    change mono 1 Kᵀ * std 4 F + std 4 F * mono 1 K = 0
    rw [std_const,step_eq,step_eq,← scalar_left,← scalar_right,← scalar_plus,
      ← put_mul,← put_mul,← put_plus,show Kᵀ * std 4 ℂ + std 4 ℂ * K = 0 from k]
    rw [show datum (0 : M) = 0 from map_zero (HahnSeries.C : ℂ →+* F).mapMatrix,scalar_zero]
  obtain ⟨Z,i,v⟩ := jet_inverse K
  refine ⟨_,cayley_sp b i,?_⟩
  have a := (Jet.linear 1 K).mul v
  have y : K+K=H := by
    rw [← two_smul ℂ K]
    exact smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0) H
  simpa only [put_id,Matrix.one_mul,Matrix.mul_one,y] using a

end SP03.Series.DiagPhase
end

module
public import SP03.JetFinite
public import SP03.CaseFlowCayley

/-! Cayley motions of symplectic frames at the first and second orders.
The coefficientwise estimates work over the Hahn field itself. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet.Action
open Matrix FiniteCore
set_option maxHeartbeats 2000000
abbrev M := ComplexMat 4
abbrev H := Mat 4 F
variable {B C Z Y : H} {A : M} {r : ℚ}

def tangent (r : ℚ) (A : M) := mono r (((2:ℂ)⁻¹) • A)
def move (B Z : H) := (1+B)*Z

theorem tangent_twice (r : ℚ) (A : M) : tangent r A + tangent r A = mono r A := by
  have v : ((2:ℂ)⁻¹) • A + ((2:ℂ)⁻¹) • A = A := by
    rw [← two_smul ℂ]
    exact smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0) _
  rw [tangent,← mono_plus,v]

theorem tangent_lie (r : ℚ) (h : lie A) : lie (tangent r A) := by
  have p : lie (((2:ℂ)⁻¹) • A) := by
    rw [lie,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,← smul_add,
      show Aᵀ * std 4 ℂ + std 4 ℂ * A = 0 from h,smul_zero]
  rw [lie,tangent,mono_trans,std_const,show datum (std 4 ℂ) = mono 0 (std 4 ℂ) from rfl,
    mono_prod,mono_prod,add_zero,zero_add,← mono_plus]
  exact (congrArg (mono r) (show _ + _ = 0 from p)).trans (mono_null r)

theorem tangent_skew (r : ℚ) (h : skew A) : (tangent r A)ᵀ = -tangent r A := by
  rw [tangent,mono_trans,transpose_smul,show Aᵀ= -A from h,smul_neg]
  exact Matrix.ext fun _ _ => HahnSeries.single_neg _ _

theorem tangent_sym (r : ℚ) (h : Aᵀ=A) : (tangent r A)ᵀ = tangent r A := by
  rw [tangent,mono_trans,transpose_smul,h]

theorem estimate (b : low r B) (t : (1-B)*Z=1) (v : low 0 Z) :
    low r (move B Z - 1) ∧ low (r+r) (move B Z - 1 - (B+B)) := by
  rw [Matrix.sub_mul,Matrix.one_mul] at t
  have e : Z - 1 = B*Z := by rw [← t]; abel
  have i := b.right v
  have j : low r (Z-1) := e.symm ▸ i
  have k := b.mul j
  constructor
  · convert i.add i using 1
    rw [move,Matrix.add_mul,Matrix.one_mul,← e]; abel
  · convert k.add k using 1
    rw [move,Matrix.add_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,← e]
    abel

theorem duality (c : Cᵀ = -B) (z : (1-B)*Z=1) (y : (1-C)*Y=1) :
    (move C Y)ᵀ * move B Z = 1 := by
  have t : Yᵀ * (1+B)=1 := by
    have k := congrArg Matrix.transpose y
    rwa [transpose_mul,transpose_sub,c,transpose_one,sub_neg_eq_add] at k
  have e : (1-B)*(1+B) = (1+B)*(1-B) := by
    simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one]
    abel
  rw [move,move,transpose_mul,transpose_add,c,transpose_one,← sub_eq_add_neg,
    Matrix.mul_assoc,← Matrix.mul_assoc (1-B),e,Matrix.mul_assoc (1+B),z,Matrix.mul_one,t]

theorem orthogonal (h : lie A) (s : skew A) :
    ∃ Q : H, Sp Q ∧ Qᵀ*Q=1 ∧ DiagPhase.Jet Q 1 A := by
  obtain ⟨Z,i,v⟩ := DiagPhase.small_inverse (mono_low 1 (((2:ℂ)⁻¹) • A))
  refine ⟨_,DiagPhase.cayley_sp (tangent_lie 1 h) i,duality (tangent_skew 1 s) i i,?_⟩
  have e := (estimate (B:=tangent 1 A) (mono_low _ _) i v).2
  rw [tangent_twice,one_add_one_eq_two] at e
  rw [DiagPhase.Jet,DiagPhase.put_id,← sub_sub]
  exact e

theorem symmetric (h : lie A) (s : Aᵀ=A) :
    ∃ Q P : H, Sp Q ∧ Pᵀ*Q=1 ∧ low 2 (Q-1) ∧ low 2 (P-1) ∧
      low 4 (Q-1-mono 2 A) ∧ low 4 (P-1+mono 2 A) := by
  let B := tangent 2 A
  have b : low 2 B := mono_low _ _
  have c : low 2 (-B) := by simpa using (low_zero 2).sub b
  obtain ⟨Z,i,v⟩ := DiagPhase.small_inverse (b.mono (show (1:ℚ) ≤ 2 by norm_num))
  obtain ⟨Y,j,w⟩ := DiagPhase.small_inverse (c.mono (show (1:ℚ) ≤ 2 by norm_num))
  obtain ⟨l,u⟩ := estimate b i v
  obtain ⟨m,r⟩ := estimate c j w
  have d : (-B)ᵀ= -B := by rw [transpose_neg,show Bᵀ=B from tangent_sym 2 s]
  refine ⟨move B Z,move (-B) Y,DiagPhase.cayley_sp (tangent_lie 2 h) i,duality d i j,l,m,?_,?_⟩
  · rw [show B+B = mono 2 A from tangent_twice 2 A,show (2:ℚ)+2=4 by norm_num] at u
    exact u
  · rw [← neg_add,show B+B = mono 2 A from tangent_twice 2 A,sub_neg_eq_add,
      show (2:ℚ)+2=4 by norm_num] at r
    exact r

end SP03.Series.Jet.Action


module
public import SP03.FlagSelections

/-! The fixed extensions are characterized by actual projective critical equations, including the residual and every extra tensor direction. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags
open Matrix Pencil
variable {m n : ℕ} {U Z : ComplexMat m}

def extra (L R : Rect m n ℂ) (i j : Idx n) : ComplexMat m :=
  L*single i j (1:ℂ) * Rᵀ

theorem extra_entry (W : ComplexMat m) (L R : Rect m n ℂ) (i j : Idx n) :
    pairing W (extra L R i j) = (Lᵀ*W*R) i j := by
  rw [pairing_swap,pairing,extra,transpose_mul,transpose_transpose,transpose_mul,
    transpose_single, trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,
    trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_single,MulOpposite.op_one,one_smul]

/-- Normalized tensor and two signed subsets of the complementary coordinates. -/
def check (U Z : ComplexMat m) (L R : Rect m n ℂ) (k : ℕ)
    (s t : Finset (Idx n)) : Prop :=
  moving U Z ∧ pairing U Z=pairing Z Z ∧ Zᵀ*std m ℂ*L=0 ∧ Z*std m ℂ*R=0 ∧
    Lᵀ*(U-Z)*Zᵀ=0 ∧ Zᵀ*(U-Z)*R=0 ∧
    s.card=k ∧ t.card=k ∧ nullOn (Lᵀ*std m ℂ*L) s s ∧ nullOn (Rᵀ*std m ℂ*R) t t ∧
    (∀ i ∈ s, ∀ j ∈ t, logNumerator U Z (extra L R i j)=0)

theorem central_iff (a : AlgebraicIndependent ℚ (flat U)) (nz : Z≠0) :
    central U Z ↔ moving U Z ∧ pairing U Z=pairing Z Z := by
  constructor
  · intro c
    exact ⟨central_moves a c nz,radial c⟩
  · rintro ⟨v,h⟩
    have b := v.normalized
    rwa [normalize,h,div_self v.2.1,one_smul] at b

theorem check_iff (a : AlgebraicIndependent ℚ (flat U)) (z : Z≠0) {L R : Rect m n ℂ}
    {d} (v : central U Z → Adapted U Z L R d) (k : ℕ) (s t : Finset (Idx n)) :
    check U Z L R k s t ↔ central U Z ∧ (s,t) ∈ lists n k := by
  by_cases c : central U Z
  · have f := v c
    have h := cross_blocks c f
    rw [check,← tests_eq f,tests]
    simp only [central_moves a c z,radial c,f.left,f.right,h.1,h.2,true_and,c,at_center c a z,
      extra_entry,nullOn]
  · rw [check,← and_assoc,← central_iff a z]
    simp [c]

end SP03.Series.Flags
end

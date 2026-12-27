module
public import RA18.Half
@[expose] public section

/-! An equivalent problem on real symmetric orthogonal matrices with
zero diagonal. It suffices to take one half of the coordinates. -/

open Matrix Finset Filter
noncomputable section
namespace RA18.Half
variable {D : ℕ}

def ReflectionTest (D : ℕ) : Prop :=
  ∀ R : Matrix (Fin (2*D)) (Fin (2*D)) ℝ,
    Rᵀ = R → R * R = 1 → (∀ i, R i i = 0) →
    ∃ e : Fin D ↪ Fin (2*D), ((D:ℝ) • (1 + R.submatrix e e) - 1).PosSemidef

private lemma compare (V : Frame (Fin (2*D)) D) (e : Fin D ↪ Fin (2*D))
    (R : Matrix (Fin (2*D)) (Fin (2*D)) ℝ)
    (he : 1 + R = (2:ℝ) • (V * Vᵀ)) :
    ((D:ℝ) • (1 + R.submatrix e e) - 1).PosSemidef ↔
      ∀ x, x ⬝ᵥ x ≤ 2 * (D:ℝ) * ((rows V e *ᵥ x) ⬝ᵥ (rows V e *ᵥ x)) := by
  have hu := congrArg (fun P : Matrix (Fin (2*D)) (Fin (2*D)) ℝ => P.submatrix e e) he
  change (1 : Matrix (Fin (2*D)) (Fin (2*D)) ℝ).submatrix e e + R.submatrix e e =
    (2:ℝ) • (V * Vᵀ).submatrix e e at hu
  rw [submatrix_one _ e.injective] at hu
  rw [hu,smul_smul,mul_comm (D:ℝ)]
  have hp := RA18.projection_iff V e
  rw [Fintype.card_fin] at hp
  simpa only [floorAt,Nat.cast_mul,Nat.cast_ofNat] using hp

theorem reflection_iff : FlatAt D D ↔ ReflectionTest D := by
  constructor
  · intro h R hs hr hz
    let P := (1/2:ℝ) • (1+R)
    have hherm : P.IsHermitian := by
      rw [IsHermitian,conjTranspose_eq_transpose_of_trivial]
      simp [P,hs]
    have hid : P * P = P := by
      unfold P
      rw [smul_mul_assoc,mul_smul_comm,smul_smul,Matrix.add_mul,
        Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,hr]
      module
    have hd (i) : P i i = 1/2 := by simp [P,hz]
    have ht : P.trace = (D:ℝ) := by
      simp only [Matrix.trace,Matrix.diag_apply,hd,sum_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
      ring
    obtain ⟨V,ho,hv⟩ := Projector.factor P hherm hid ht
    obtain ⟨e,he⟩ := h V ho (fun i => by rw [hv]; exact hd i)
    refine ⟨e,(compare V e R ?_).mpr he⟩
    rw [hv]
    unfold P
    rw [smul_smul]
    norm_num
  intro h V ho hf
  let P := V * Vᵀ
  let R := (2:ℝ) • P - 1
  obtain ⟨hp,hid,_⟩ := Projector.properties ho
  have hs : Rᵀ = R := by
    have he : Pᵀ = P := hp.isSymm
    simp [R,he]
  have hr : R * R = 1 := by
    have hi : P * P = P := hid
    unfold R
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,
      smul_mul_assoc,mul_smul_comm,hi]
    module
  have hz (i) : R i i = 0 := by
    simp [R,P,hf]
  obtain ⟨e,he⟩ := h R hs hr hz
  exact ⟨e,(compare V e R (by unfold R P; module)).mp he⟩

theorem reflection_conjecture :
    Conjecture ↔ ∃ᶠ D : ℕ in atTop, ReflectionTest D := by
  simpa only [one_mul,reflection_iff] using
    (Uniform.all_iff.trans (exact_iff (C := 1) one_pos))

#print axioms reflection_iff
#print axioms reflection_conjecture
end RA18.Half

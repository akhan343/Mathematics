module
public import SP03.DiagSectorResidual

/-! The singular local length is thirty-two times the dimension of the joint-character kernel. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit.Diagonal
open Matrix Matching Census PrimeLift PrimeFiber Module
variable {d : I₄ → ℂ} {n : ℕ}

namespace Part
variable (T : Part d)

theorem reflected (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    finrank ℂ (minus d ⊓ T.space : Submodule ℂ (A d)) =
      2 * finrank ℂ (mirrorMinus d ⊓ T.space : Submodule ℂ (A d)) := by
  let := Series.Gauge.Plane.Pole.finite_length f
  let P := mirrorPlus d ⊓ T.space
  let Q := mirrorMinus d ⊓ T.space
  obtain ⟨t⟩ := Quarter.lift_exists v
  have k : finrank ℂ P=finrank ℂ Q := by
    apply le_antisymm
    · apply t.rank_le
      intro x r
      obtain ⟨h,y⟩ := mem_mirrorPlus.mp r.1
      exact ⟨mem_mirrorMinus.mpr ⟨t.keeps h,by rw [t.reverses h,y]⟩,T.lift t r.2⟩
    apply t.rank_le
    intro x r
    obtain ⟨h,y⟩ := mem_mirrorMinus.mp r.1
    exact ⟨mem_mirrorPlus.mpr ⟨t.keeps h,by rw [t.reverses h,y,map_neg,neg_neg]⟩,T.lift t r.2⟩
  have a : P ⊓ Q=⊥ := eq_bot_iff.mpr
    ((inf_le_inf inf_le_left inf_le_left).trans (mirror_inf d).le)
  have b : P ⊔ Q=minus d ⊓ T.space := by
    apply le_antisymm (sup_le (inf_le_inf inf_le_left le_rfl) (inf_le_inf inf_le_left le_rfl))
    intro x h
    have y := mu_minus h.1
    have p : x + mu d x ∈ P :=
      ⟨mem_mirrorPlus.mpr ⟨(minus d).add_mem h.1 y,by rw [map_add,mu2,add_comm]⟩,
       (T.space).add_mem h.2 (T.mir h.2)⟩
    have q : x - mu d x ∈ Q :=
      ⟨mem_mirrorMinus.mpr ⟨(minus d).sub_mem h.1 y,by rw [map_sub,mu2,neg_sub]⟩,
       (T.space).sub_mem h.2 (T.mir h.2)⟩
    have u : (2:ℂ) • x ∈ P ⊔ Q := by
      rw [two_smul]
      exact Submodule.mem_sup.mpr ⟨_,p,_,q,by abel⟩
    simpa only [inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)] using
      (P ⊔ Q).smul_mem (2:ℂ)⁻¹ u
  have e := Submodule.finrank_sup_add_finrank_inf_eq P Q
  rwa [b,a,finrank_bot,add_zero,k,← two_mul] at e

theorem length (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    finrank ℂ T.space = 32 * finrank ℂ (mirrorMinus d ⊓ T.space : Submodule ℂ (A d)) := by
  rw [eight T v f,parity T v f,reflected T v f]; ring
end Part

def defect (d : I₄ → ℂ) :=
  finrank ℂ (mirrorMinus d ⊓ residual d : Submodule ℂ (A d))

theorem residual_length (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    finrank ℂ (residual d) = 32 * defect d := by
  exact (supported d).length v f

theorem character_count (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    finrank ℂ (mirrorMinus d) = 12 + Census32.units d + defect d := by
  let := Series.Gauge.Plane.Pole.finite_length f
  have a := residual_dim d
  rw [Census32.thirty_two v,residual_length v f,length_thirty_two v f] at a
  omega

theorem reg_loss (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    Census32.deficit d = 32 * defect d + loss d := by
  let := Series.Gauge.Plane.Pole.finite_length f
  have a := residual_dim d
  rw [residual_length v f] at a
  have g : finrank ℂ (A d) ≤ edDegree 4 := Series.Gauge.Plane.Pole.length_le_degree f
  unfold Census32.deficit loss; omega

theorem character_763 (v : AlgebraicIndependent ℚ d) :
    finrank ℂ (mirrorMinus d)=763 ↔ Finite (Fiber d) ∧ Census32.units d + defect d=751 := by
  constructor
  · intro h
    have f := finite_of_pos v (by rw [h]; decide)
    exact ⟨f,by rw [character_count v f] at h; omega⟩
  rintro ⟨f,h⟩
  rw [character_count v f]
  omega

theorem generic (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    GenericCount 4 31392 ↔ 32*(Census32.units d + defect d)+loss d=24032 := by
  rw [generic_iff_degree,degree_of_positive v ((finite_iff_positive v).mp f),character_count v f]
  omega

theorem no_equality (v : AlgebraicIndependent ℚ d) (h : 0 < loss d)
    (g : GenericCount 4 31392) : finrank ℂ (mirrorMinus d)<763 := by
  by_cases t : 0 < finrank ℂ (mirrorMinus d)
  · rw [generic_iff_degree,degree_of_positive v t] at g
    omega
  omega

end SP03.Triple.FourSplit.Diagonal
end

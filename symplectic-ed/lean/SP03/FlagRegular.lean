module
public import SP03.FlagIncidence

/-! Surjectivity of the differential cutting out the incidence of two transverse extensions, at every point of that incidence. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags
open Matrix Pencil
variable {m n : ℕ} {U Z : ComplexMat m}

open Gauge
variable {r : ℕ}

def variation (A H : Tall n r ℂ) :=
  Hᵀ * std n ℂ * A + Aᵀ * std n ℂ * H = 0

abbrev LeftInv (A : Tall n r ℂ) := ∃ E : Tall n r ℂ, Eᵀ*A = 1

def smoothFibres (V : ComplexMat n) (r : ℕ) :=
  ∀ A B : Tall n r ℂ, LeftInv A → LeftInv B →
    Aᵀ * std n ℂ * A=0 → Bᵀ * std n ℂ * B=0 → Aᵀ * std n ℂ * V * B=0 →
    ∀ D : Sq r ℂ, ∃ H K, variation A H ∧ variation B K ∧
      Hᵀ * std n ℂ * V * B + Aᵀ * std n ℂ * V * K=D

abbrev deriv (d : Derivation ℚ ℂ ℂ) : ℂ →+ ℂ := d.toLinearMap.toAddMonoidHom

theorem deriv_rule (d : Derivation ℚ ℂ ℂ) : Leib (deriv d) := by
  intro x y
  change d (x*y)=d x*y+x*d y
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

theorem diff_motion {A : Tall n r ℂ} (d : Derivation ℚ ℂ ℂ) (a : Aᵀ*std n ℂ*A=0) :
    variation A (diff (deriv d) A) := by
  have e := congrArg (diff (deriv d)) a
  rw [dmul (deriv_rule d),dmul (deriv_rule d),dtr,
    show diff (deriv d) (std n ℂ) = 0 from md_std d,dnil,Matrix.mul_zero,add_zero] at e
  exact e

theorem smooth_independent {V : ComplexMat n} (a : AlgebraicIndependent ℚ (flat V)) (r : ℕ) :
    smoothFibres V r := by
  rintro A B ⟨E,e⟩ ⟨F,f⟩ s t k D
  let Y := std n ℂ*E*D*Fᵀ
  obtain ⟨d,b⟩ := independent_free a (flat Y)
  have h : diff (deriv d) V=Y := Matrix.ext fun i j => b (i,j)
  have l : Aᵀ*std n ℂ*Y*B = -D := by
    rw [show Y=std n ℂ*E*D*Fᵀ from rfl,Matrix.mul_assoc (Aᵀ*_),
        Matrix.mul_assoc (std n ℂ*E*D),f,Matrix.mul_one,
        ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc Aᵀ,std_square,
        Matrix.mul_neg,Matrix.mul_one,Matrix.neg_mul,back_pair e,Matrix.neg_mul,Matrix.one_mul]
  refine ⟨_,_,diff_motion d s,diff_motion d t,?_⟩
  have w := congrArg (diff (deriv d)) k
  rw [dmul (deriv_rule d),dmul (deriv_rule d),dmul (deriv_rule d),dtr,
    show diff (deriv d) (std n ℂ) = 0 from md_std d,h,dnil,Matrix.mul_zero,add_zero,
    Matrix.add_mul,l] at w
  rw [← sub_eq_zero]
  simpa only [sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using w

theorem all_fibres (a : AlgebraicIndependent ℚ (flat U)) (c : central U Z) :
    ∃ G E : Rect m (m-Z.rank) ℂ, ∃ K,
      DualPair (flipJ Z) K ∧ Embeds (complement (flipJ Z) K) E ∧
      Embeds (complement (sharp (flipJ Z)) (sharp K)) G ∧
      Split (smaller G E (U-Z)) ∧ ∀ r, smoothFibres (smaller G E (U-Z)) r := by
  obtain ⟨K,E,G,t,h,g⟩ := fixed_frames a c
  have k := smaller_independent a c t.cut t.adj.cut g h
  exact ⟨_,_,_,t,h,g,split_at k,smooth_independent k⟩

end SP03.Series.Flags
end

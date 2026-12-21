module
public import SP03.FlagFiberRank

/-! Dimension and determinant formula for the contribution of each fixed zero to the cotangent class. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags
open Matrix Pencil
variable {m n : ℕ} {U Z : ComplexMat m}

open Module
variable {P Q : Plane n} {L R : Rect m n ℂ} {d : Fin n → ℂ} {k : ℕ}

def lowerIndex (k : ℕ) : Cells k ≃ Σ i : Fin k, Fin i.val where
  toFun x := ⟨x.val.2,⟨x.val.1.val,x.property⟩⟩
  invFun x := ⟨(⟨x.2.val,lt_trans x.2.isLt x.1.isLt⟩,x.1),x.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem rank_cells (k : ℕ) : 2*Fintype.card (Cells k)=k*(k-1) := by
  rw [Fintype.card_congr (lowerIndex k),Fintype.card_sigma,mul_comm]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i),Finset.sum_range_id_mul_two]

theorem transverse_rank (v : Adapted U Z L R d) (p : TransverseZero U Z L R k P Q) :
    k*(k-1)+k*k+finrank ℂ (directionsAt U Z L R P Q)=2*(k*(2*n-k)) := by
  have t := (transverse_iff _).mp p
  have b := coord_support t.1
  have c := coord_support t.2.1
  have h := (fixed_iff v k (supportPlane P) (supportPlane Q)).mp (by rw [b,c]; exact t)
  have e := rank_total v.simple h
  rw [b,c,rank_cells] at e
  rw [directionsAt,v.lgram,v.rgram,v.residual]
  exact e

theorem transverse_sign (v : Adapted U Z L R d) (p : TransverseZero U Z L R k P Q) :
    (-1:ℂ)^finrank ℂ (directionsAt U Z L R P Q)=(-1:ℂ)^k := by
  have z := transverse_rank v p
  have w : k*(k-1)+k*k=k+2*(k*(k-1)) := by
    cases k with
    | zero => decide
    | succ k => rw [Nat.succ_sub_one];ring
  rw [w] at z
  rw [neg_one_pow_eq_pow_mod_two,neg_one_pow_eq_pow_mod_two k]
  congr 1
  omega

def detRatio {V : Type} [AddCommGroup V] [Module ℂ V] (f : Module.End ℂ V) :=
  LinearMap.det (-f.dualMap) / LinearMap.det f

theorem ratio_eq {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) (a : Function.Injective f) :
    detRatio f = (-1:ℂ)^finrank ℂ V := by
  have g : LinearMap.det f ≠ 0 := by
    rw [Ne,LinearMap.det_eq_zero_iff_ker_ne_bot,not_not,LinearMap.ker_eq_bot];exact a
  rw [detRatio,← neg_one_smul ℂ f.dualMap,LinearMap.det_smul,LinearMap.det_dualMap,
    Subspace.dual_finrank_eq,mul_div_cancel_right₀ _ g]

def residue (v : Adapted U Z L R d) (p : TransverseZero U Z L R k P Q) : ℂ :=
  let u := (diag_iff _).mpr ((transverse_iff _).mp p).1
  let w := (diag_iff _).mpr ((transverse_iff _).mp p).2.1
  let a := invariant_three v
  detRatio ((linField u w).restrict (restricts a.1 a.2.1 a.2.2 u w))

theorem residue_eq (v : Adapted U Z L R d) (p : TransverseZero U Z L R k P Q) :
    residue v p = (-1:ℂ)^k := by
  unfold residue
  dsimp only
  have t := invariant_three v
  rw [ratio_eq _ (simple t.1 t.2.1 t.2.2 _ _).1]
  exact transverse_sign v p

end SP03.Series.Flags
end

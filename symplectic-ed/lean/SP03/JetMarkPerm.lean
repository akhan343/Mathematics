module
public import SP03.JetSpotParity
public import SP03.JetSpotOrdinary

/-! Paired permutations carry the normalized marked frame to all three pairings. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetMark
open Matrix
set_option maxHeartbeats 3500000

open Matching AlgBridge DiagPhase.FlowPole
abbrev Perm := Fin 4 ≃ Fin 4

def perm : Fin 3 → Perm :=
  ![(Equiv.swap 2 3).trans (Equiv.swap 1 2),
    (Equiv.swap 1 2).trans (Equiv.swap 0 1),Equiv.refl _]

def factor : Fin 3 → ℂ := ![1,-Complex.I,1]

theorem factor_ne (k : Fin 3) : factor k ≠ 0 := by
  fin_cases k <;> simp [factor]

theorem blades (k : Fin 3) (a b : Fin 4) :
    let w := DiagPhase.marked k true
    blade 1 1 Complex.I 0 a b =
      factor k * blade 1 w.1 w.2.1 w.2.2 (perm k a) (perm k b) := by
  have p0 : ⇑(perm 0) = ![0,2,3,1] := by funext z; fin_cases z <;> rfl
  have p1 : ⇑(perm 1) = ![1,2,0,3] := by funext z; fin_cases z <;> rfl
  have p2 : ⇑(perm 2) = ![0,1,2,3] := by funext z; fin_cases z <;> rfl
  fin_cases k <;> fin_cases a <;> fin_cases b <;>
    norm_num [p0,p1,p2,factor,DiagPhase.marked,phaseBit,signBit,blade,six,
      Complex.I_mul_I]

theorem permuted (d : Idx 4 → ℂ) (k : Fin 3) :
    Matching.place (perm k) (chart (d ∘ both (perm k)) Complex.I 1 0) =
      factor k • standard d (.inl k) := by
  let g := perm k
  have j (a : Fin 4) : scaleRoot (d ∘ both g) a = scaleRoot d (g a) := rfl
  have v : phaseBit true = Complex.I := by simp [phaseBit,signBit]
  rw [standard,DiagPhase.raw,chart]
  simp only [DiagPhase.xyz,rep,zero_pow (by decide : 2≠0),sub_zero,add_zero,mul_one,
    mul_zero,v,show signBit true=1 from rfl,family,blocks_lift _ Complex.I_mul_I]
  ext i l
  obtain ⟨i,rfl⟩ := (both g).surjective i
  obtain ⟨l,rfl⟩ := (both g).surjective l
  rw [show perm k = g from rfl,place_apply,Matrix.smul_apply,smul_eq_mul]
  rcases i with i|i <;> rcases l with l|l <;>
    simp only [invB,pull,undoMat,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
      fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.mul_diagonal,Matrix.diagonal_mul,
      Matrix.smul_apply,smul_eq_mul,Matrix.neg_apply,j,blades k i l] <;>
    simp [both,AlgBridge.ratio,minus,plus,g] <;> ring

def rows (g : Perm) (L : ComplexMat 4) := L.submatrix (both g).symm id

theorem rows_mul (g : Perm) (L R : ComplexMat 4) :
    rows g L * R = rows g (L*R) :=
  submatrix_mul_equiv L R (both g).symm (Equiv.refl _) id

theorem mul_rows (g : Perm) (L R : ComplexMat 4) :
    Matching.place g L * rows g R = rows g (L*R) :=
  submatrix_mul_equiv L R (both g).symm (both g).symm id

theorem rows_tr (g : Perm) (L R : ComplexMat 4) : (rows g L)ᵀ * rows g R = Lᵀ * R :=
  submatrix_mul_equiv Lᵀ R id (both g).symm id

theorem rows_pair (g : Perm) (L R : ComplexMat 4) :
    rows g L * (rows g R)ᵀ = Matching.place g (L*Rᵀ) :=
  submatrix_mul_equiv L Rᵀ (both g).symm (Equiv.refl _) (both g).symm

theorem rows_std (g : Perm) (L : ComplexMat 4) : std 4 ℂ * rows g L = rows g (std 4 ℂ * L) :=
  (congrArg (fun M => M * rows g L) (place_std g).symm).trans (mul_rows g _ _)

theorem row_frame {L R : ComplexMat 4} (g : Perm) (w : DiagPole.Frame L R DiagPole.e) :
    DiagPole.Frame (rows g L) (rows g R) DiagPole.e := by
  constructor
  · rw [Matrix.mul_assoc,rows_std,rows_tr,← Matrix.mul_assoc,w.left]
  · rw [Matrix.mul_assoc,rows_std,rows_tr,← Matrix.mul_assoc,w.right]
  · rw [rows_tr,w.metric]
  rw [rows_std,rows_mul,w.eig]

theorem row_data (d : Idx 4 → ℂ) (g : Perm) {L R P : ComplexMat 4}
    (w : diagonal (d ∘ both g) * R = L * P) :
    diagonal d * rows g R = rows g L * P := by
  have k : Matching.place g (diagonal (d ∘ both g)) = diagonal d := by
    ext i j
    obtain ⟨i,rfl⟩ := (both g).surjective i
    obtain ⟨j,rfl⟩ := (both g).surjective j
    simp [place_apply,diagonal_apply]
  rw [← k,mul_rows,w,rows_mul]

#print axioms permuted
#print axioms row_frame

end SP03.Series.JetMark
end

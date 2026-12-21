module
public import SP03.CensusSign

/-! Exact splitting for fixed points, including singular solutions. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Census
open Matrix PrimeLift PrimeFiber Matching

open Series.Gauge.Plane.Pole
variable {m n : ℕ} {d : Idx m → ℂ}

theorem placed {e : Fin m ≃ Fin n} {a : Idx n → ℂ} {X : ComplexMat m} :
    critical (diagonal a) (place e X) ↔ critical (diagonal (a ∘ both e)) X := by
  have l : place e (diagonal (a ∘ both e)) = diagonal a := by
    ext i j
    obtain ⟨i,rfl⟩ := (both e).surjective i
    obtain ⟨j,rfl⟩ := (both e).surjective j
    simp [place_apply,diagonal_apply]
  have t (A : ComplexMat m) : place e Aᵀ=(place e A)ᵀ := rfl
  rw [polynomial_system,polynomial_system]
  unfold Sp skew residual
  exact and_congr
    (by conv_rhs => rw [← (place e).injective.eq_iff]
        simp only [map_mul,t,place_std])
    (by conv_rhs => rw [← (place e).injective.eq_iff]
        simp only [t,map_mul,map_neg,map_sub,l,place_std])

theorem together {a : Idx (m+n) → ℂ} {X : ComplexMat m} {Y : ComplexMat n} :
    critical (diagonal a) (block X Y) ↔
      critical (diagonal (a ∘ left m n)) X ∧ critical (diagonal (a ∘ Matching.right m n)) Y := by
  rw [diag_split a,polynomial_system,Sp,skew,residual,← block_std,block_sub,block_tr,block_tr,
    block_mul,block_mul,block_mul,block_mul,block_tr,block_neg,block_inj,block_inj,
    polynomial_system,polynomial_system]
  exact ⟨fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩⟩

def Cuts (m n : ℕ) (X : ComplexMat (m+n)) :=
  ∀ i j, X (left m n i) (Matching.right m n j)=0 ∧ X (Matching.right m n j) (left m n i)=0

theorem cut_iff (X : ComplexMat (m+n)) : Cuts m n X ↔ ∃ A B, X=block A B := by
  constructor
  · intro z
    refine ⟨X.submatrix (left m n) (left m n),X.submatrix (Matching.right m n)
      (Matching.right m n),?_⟩
    ext i j
    obtain ⟨i,rfl⟩ := (mergeIdx m n).surjective i
    obtain ⟨j,rfl⟩ := (mergeIdx m n).surjective j
    rw [block_apply]
    rcases i with i|i <;> rcases j with j|j
    · rfl
    · exact (z i j).1
    · exact (z j i).2
    · rfl
  · rintro ⟨A,B,rfl⟩ i j
    simp [left,Matching.right,block_apply]

end SP03.Triple.Census

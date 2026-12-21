module
public import SP03.FlagTensor

/-! Equivalence of the critical tensor equations with centrality and vanishing of the residual on the two planes. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags
open Matrix Pencil
variable {m n : ℕ} {U Z : ComplexMat m}

open Gauge
variable {r : ℕ} {A B : Tall m r ℂ} {K S T : Sq r ℂ}

theorem from_station (c : Station (std m ℂ) U A B K S T) :
    central U (matrix A B K) := by
  let W := U-matrix A B K
  have x : skew (Wᵀ*A*K*Bᵀ*std m ℂ) := skew_of c.skewT c.second
  have y : skew (W*B*Kᵀ*Aᵀ*std m ℂ) := skew_of c.skewS c.first
  have annihilate {C : Tall m r ℂ} (i : Cᵀ*std m ℂ*C=0) (D : Matrix (Fin r) (Idx m) ℂ) :
      (C*D)ᵀ*std m ℂ*(C*D)=0 := by
    rw [transpose_mul,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc Cᵀ,
      ← Matrix.mul_assoc (Cᵀ*_),i,Matrix.zero_mul,Matrix.mul_zero]
  have z : (matrix A B K)ᵀ*std m ℂ*matrix A B K=0 := by
    rw [matrix, Matrix.mul_assoc A K]
    exact annihilate c.isoA _
  have t : matrix A B K*std m ℂ*(matrix A B K)ᵀ=0 := by
    have e := annihilate c.isoB (A*K)ᵀ
    rw [transpose_mul B,transpose_transpose] at e
    rwa [matrix,transpose_mul (A*K),transpose_transpose]
  apply incident_iff.mpr
  refine ⟨⟨z,?_⟩,⟨by rwa [transpose_transpose],?_⟩⟩
  · simpa only [W,matrix,Matrix.mul_assoc] using x
  · simpa only [W,matrix,transpose_mul,transpose_transpose,Matrix.mul_assoc] using y

theorem incidence {E F : Tall m r ℂ} (g : Eᵀ*A=1) (h : Fᵀ*B=1) :
    (∃ S T, Station (std m ℂ) U A B K S T) ↔
      central U (matrix A B K) ∧ Aᵀ*std m ℂ*A=0 ∧ Bᵀ*std m ℂ*B=0 ∧
        Aᵀ*(U-matrix A B K)*B=0 := by
  constructor
  · rintro ⟨S,T,v⟩
    exact ⟨from_station v,v.isoA,v.isoB,v.core⟩
  rintro ⟨c,x,y,t⟩
  have a := incident_iff.mp c
  let W := U-matrix A B K
  have b : skew (W*B*Kᵀ*Aᵀ*std m ℂ) := by
    simpa only [W,matrix,transpose_mul,transpose_transpose,Matrix.mul_assoc] using a.2.2
  have d : skew (Wᵀ*A*K*Bᵀ*std m ℂ) := by
    simpa only [W,matrix,Matrix.mul_assoc] using a.1.2
  obtain ⟨s,e⟩ := recover g b
  obtain ⟨u,f⟩ := recover h d
  exact ⟨_,_,x,y,t,s,u,e,f⟩

end SP03.Series.Flags
end

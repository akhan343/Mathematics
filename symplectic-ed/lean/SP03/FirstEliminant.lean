module
public import SP03.CentreCertificate

/-! The central eliminant at rank one in every ambient dimension. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m : ℕ} {K : Type} [Field K] {U P : ComplexMat m}

def shiftedGram (A : Mat m K) := (Aᵀ*A).trace • (1:Mat m K) - Aᵀ*A

theorem shifted_change (A : Mat m K) (f : K →+* ℂ) :
    (shiftedGram A).map f=shiftedGram (f.mapMatrix A) := by
  ext i j
  simp only [shiftedGram,Matrix.map_apply,RingHom.mapMatrix_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul,trace,diag_apply,Matrix.mul_apply,transpose_apply,
    Matrix.one_apply,map_sum,map_mul,map_sub,apply_ite f,map_one,map_zero]

theorem projector_distance (h : Projection (Uᵀ*U) P) :
    ∃ c : ℂ, Uᵀ*U*P=c • P ∧ value U (U*P)=(Uᵀ*U).trace-c := by
  obtain ⟨s,e,g,r⟩ := h
  obtain ⟨c,t⟩ := rank_one_sandwich r (Uᵀ*U)
  rw [g,Matrix.mul_assoc (Uᵀ*U),e] at t
  have tr : P.trace=1 := by rw [trace_projection P e,r,Nat.cast_one]
  have b : (U*P-U)ᵀ*(U*P-U)=Uᵀ*U-Uᵀ*U*P := by
    rw [transpose_sub,transpose_mul,s,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc P Uᵀ,g,
      Matrix.mul_assoc (Uᵀ*U),e,sub_self]
    abel
  exact ⟨c,t,by rw [value,pairing,b,trace_sub,t,trace_smul,tr,smul_eq_mul,mul_one]⟩

theorem distance_root (h : Projection (Uᵀ*U) P) :
    (shiftedGram U).charpoly.IsRoot (value U (U*P)) := by
  obtain ⟨c,e,g⟩ := projector_distance h
  rw [Polynomial.IsRoot.def,eval_charpoly,g]
  let q := (Uᵀ*U).trace-c
  let A := Matrix.scalar (Idx m) q-shiftedGram U
  have z : A*P=0 := by
    unfold A
    rw [shiftedGram,Matrix.sub_mul,Matrix.sub_mul,e,Matrix.smul_mul,one_mul,
      show Matrix.scalar (Idx m) q=q • (1:ComplexMat m) by ext i j; by_cases w : i = j <;> simp [Matrix.scalar_apply,w],
      Matrix.smul_mul,one_mul,show q = (Uᵀ*U).trace-c from rfl,sub_smul,sub_self]
  by_contra ne
  have t := nonsing_inv_mul_cancel_left A P (isUnit_iff_ne_zero.mpr ne)
  rw [z,mul_zero] at t
  have k := h.2.2.2
  rw [← t,rank_zero] at k
  contradiction

theorem first_eliminant (m : ℕ) :
    centralCertificate m 1 (shiftedGram (genericMatrix m)).charpoly ∧
      (shiftedGram (genericMatrix m)).charpoly.natDegree=centreCount m 1 := by
  refine ⟨⟨(charpoly_monic _).ne_zero,?_⟩,by
    rw [charpoly_natDegree_eq_dim,(end_counts m).2]
    simp [Idx,two_mul]⟩
  obtain ⟨U,a,_⟩ := witnesses m
  obtain ⟨f,h⟩ := embed_data a
  let := f.toAlgebra
  have e : (algebraMap (DataField m) ℂ).mapMatrix (genericMatrix m)=U :=
    Matrix.ext fun i j => h (i,j)
  rw [relation_iff,← charpoly_map,shifted_change,e]
  intro z
  have s := (simple_independent a).1
  let P := U⁻¹*z.val
  have l : U*P=z.val := mul_nonsing_inv_cancel_left U z.val s
  rw [← l]
  exact distance_root ((central_projector s).mp (by rw [l]; exact z.property))

end SP03.Series
end

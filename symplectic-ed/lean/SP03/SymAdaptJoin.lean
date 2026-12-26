module
public import SP03.SymAdaptSide
public import SP03.SymSpectrumLinear
public import SP03.SymSpectrumDivide

/-! Combine the two compressed commutators with the cubic identity. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.Adapt
open Matrix
set_option maxHeartbeats 1600000
variable {R K r : Type} [CommRing R] [IsDomain R] [Field K] [Fintype r] [DecidableEq r]
  {ρ : R →+* K} {A B U V H : Matrix r r R} {t : R}
  {T X C : Matrix r r K}

theorem join (two : (2:K) ≠ 0) (small : ρ t = 0) (ne : t ≠ 0)
    (a : Aᵀ = A) (b : Bᵀ = B) (p : B*A = t • H) (red : H.map ρ = T)
    (h : Side ρ t A B U T X) (j : Side ρ t B A V Tᵀ (-Cᵀ)) :
    T.trace = 0 ∧ ∀ n : ℕ, (C*T^(2*n)*X).trace = 0 := by
  obtain ⟨E,R',e,h'⟩ := h.data
  obtain ⟨F,S,f,j'⟩ := j.data
  have map {M N : Matrix r r R} (h : M=N) : M.map ρ=N.map ρ := congrArg (fun Z => Z.map ρ) h
  have ab := congrArg Matrix.transpose p
  rw [transpose_mul,a,b,transpose_smul] at ab
  have ta : A*H=Hᵀ*A := by
    apply smul_right_injective _ ne
    dsimp only
    rw [← Matrix.mul_smul,← Matrix.smul_mul,← p,← ab,← Matrix.mul_assoc]
  have tb : H*B=B*Hᵀ := by
    apply smul_right_injective _ ne
    dsimp only
    rw [← Matrix.smul_mul,← Matrix.mul_smul,← p,← ab,Matrix.mul_assoc]
  have w : A*Vᵀ+Vᵀᵀ*A=t • F := by rw [transpose_transpose,add_comm,f]
  have qa := map a
  have qb := map b
  have qab := map ab
  have qta := map ta
  have qtb := map tb
  have qu := map e
  have qw := map w
  simp only [Matrix.map_mul,Matrix.transpose_map,map_scale,small,zero_smul,map_sum,
    transpose_transpose,red] at qa qb qab qta qtb qu qw
  let W := (V.map ρ)ᵀ
  have aw : A.map ρ * W = -(Wᵀ*A.map ρ) := by
    unfold W
    rw [transpose_transpose,eq_neg_iff_add_eq_zero]
    exact qw
  have z : A.map ρ * (T*W+W*T) = 0 := by
    obtain ⟨Z,k⟩ := j'.anti
    have v := congrArg Matrix.transpose k
    rw [transpose_add,transpose_mul,transpose_mul,transpose_mul,transpose_transpose, qb,add_comm] at v
    unfold W
    rw [v,← Matrix.mul_assoc,qab,Matrix.zero_mul]
  have zz : A.map ρ * (W*W+1) = 0 := by
    obtain ⟨Z,k⟩ := j'.square
    have v := congrArg Matrix.transpose k
    rw [transpose_add,transpose_mul,transpose_one,transpose_mul,qb] at v
    unfold W
    rw [v,← Matrix.mul_assoc,qab,Matrix.zero_mul]
  have c : C=T*W+B.map ρ*S := by
    have v := congrArg Matrix.transpose j'.val
    rw [transpose_neg,transpose_transpose,transpose_sub,transpose_neg,transpose_mul,transpose_mul,
      transpose_transpose,transpose_transpose,qb,← neg_add',neg_inj] at v
    exact v
  refine ⟨trace_linear two ⟨_,qta⟩ h'.stable ⟨-Wᵀ,by rw [Matrix.neg_mul,aw]⟩ h'.anti z h'.square zz,
    fun n => ?_⟩
  apply even_tr two qa qb qab qta qtb (eq_neg_iff_add_eq_zero.mpr qu) aw h'.stable
    h'.anti z h'.val c
  have d := divide_reduced ρ ne a b p e w (2*n+1)
  simp only [RingHom.mapMatrix_apply,Matrix.transpose_map,red,h'.error,j'.error,
    transpose_transpose] at d
  exact d

#print axioms join
end SP03.SymmetricCut.Place.Adapt
end

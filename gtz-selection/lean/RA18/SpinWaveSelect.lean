module
public import RA18.SpinWaveRows
@[expose] public section
/-! Direct selection in the low-variance region. -/
noncomputable section
open Matrix Finset
namespace RA18.Fourth.Spin.Wave
set_option maxHeartbeats 2500000

private theorem gram_floor (B : Mat) (hl : ∀ i, 0 < len (B i))
    (ht : ∀ i, |errLen (B i)| ≤ 1/2)
    (h : 0 < score (cosine (B 1) (B 2)) (cosine (B 2) (B 0)) (cosine (B 0) (B 1))
      (errLen (B 0)) (errLen (B 1)) (errLen (B 2))) (y : J → ℝ) :
    21/20*(y ⬝ᵥ y) ≤ ((Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y)) := by
  have he : ((Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y)) = y ⬝ᵥ ((B * Bᵀ) *ᵥ y) := by
    rw [← mulVec_mulVec,dotProduct_mulVec y B,← mulVec_transpose]
  rw [he]
  have hd (i) : diag (errLen (B i)) * (len (B i))^2 * (y i)^2 =
      ((B i ⬝ᵥ B i)-21/20)*(y i)^2 := by
    have hp := hl i
    unfold diag errLen
    rw [← len_sq]
    field_simp
    ring
  have hc (i j) : cosine (B i) (B j) * (len (B i) * y i) * (len (B j) * y j) =
      (B i ⬝ᵥ B j)*y i*y j := by
    have hi := hl i
    have hj := hl j
    unfold cosine
    field_simp
  have hp (i j) := cos_bound _ _ (hl i) (hl j)
  have hT := triangle _ _ _ _ _ _ (hp 1 2) (hp 2 0) (hp 0 1)
    (ht 0) (ht 1) (ht 2) h (len (B 0)*y 0) (len (B 1)*y 1) (len (B 2)*y 2)
  have he' (i j) : (B * Bᵀ) i j = B i ⬝ᵥ B j := rfl
  simp only [mulVec,dotProduct,Fin.sum_univ_three]
  simp only [he',dotProduct_comm (B 1) (B 0),dotProduct_comm (B 0) (B 2),
    dotProduct_comm (B 2) (B 1)]
  linarith only [hT,hd 0,hd 1,hd 2,hc 1 2,hc 2 0,hc 0 1]

private theorem transpose (B : Mat)
    (h : ∀ y, 21/20*(y ⬝ᵥ y) ≤ ((Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y))) (v : J → ℝ) :
    21/20*(v ⬝ᵥ v) ≤ ((B *ᵥ v) ⬝ᵥ (B *ᵥ v)) := by
  let t := Real.sqrt (20/21)
  have ht : t^2 = 20/21 := Real.sq_sqrt (by norm_num)
  have h₁ : floorAt 1 (t • Bᵀ) := by
    intro y
    rw [Nat.cast_one,one_mul,smul_mulVec,dotProduct_smul,smul_dotProduct,smul_eq_mul,
      smul_eq_mul,← mul_assoc,← sq,ht]
    linarith only [h y]
  have h₂ := floor_transpose h₁ v
  rw [transpose_smul,transpose_transpose,Nat.cast_one,one_mul,smul_mulVec,
    dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,ht] at h₂
  linarith only [h₂]

private theorem dev_cauchy (C : Mat) (v : J → ℝ) :
    (v ⬝ᵥ (C *ᵥ v) - mean C*(v ⬝ᵥ v))^2 ≤ usq C*(2/3*(v ⬝ᵥ v)^2) := by
  let f : Vec := fun i => v i.1*v i.2 - if i.1=i.2 then (v ⬝ᵥ v)/3 else 0
  have hs : (bvec C ⬝ᵥ f)^2 ≤ (bvec C ⬝ᵥ bvec C)*(f ⬝ᵥ f) := by
    simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ (bvec C) f
  have h₁ : f ⬝ᵥ f = 2/3*(v ⬝ᵥ v)^2 := by
    simp [f,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_three]
    ring
  have h₂ : bvec C ⬝ᵥ f = v ⬝ᵥ (C *ᵥ v) - mean C*(v ⬝ᵥ v) := by
    simp [bvec,flat,dev,mean,trace,Matrix.one_apply,mulVec,f,dotProduct,
      Fintype.sum_prod_type,Fin.sum_univ_three]
    ring
  rw [h₁,h₂] at hs
  exact hs

theorem target_bound (X : Op) (C : Mat) (hx : Normal X) (hc : C.IsSymm)
    (hb : Bounds (X-sqr E) C) (h : var X+6*(1-xx C) < 3/25) (v : J → ℝ) :
    v ⬝ᵥ (C *ᵥ v) ≤ 229/200*(v ⬝ᵥ v) := by
  have hu : usq C ≤ 31/1000 := by
    rcases (usq_nn C).eq_or_lt with a|a
    · linarith
    have hv := Blend.var_lower X C hx hc a
    have hl : mm C ≤ 31/20 := by
      have he := hb.mle
      have hi := hb.xhi
      nlinarith only [hv,h,he,hi]
    linarith only [h,var_nonneg _ hx,hb.ident,
      mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hb.xhi)]
  have ha : mean C ≤ 1 := by
    have e := hb.xhi
    unfold xx at e
    nlinarith only [e]
  have hd : v ⬝ᵥ (C *ᵥ v)-mean C*(v ⬝ᵥ v) ≤ 29/200*(v ⬝ᵥ v) := by
    have h₁ := (dev_cauchy C v).trans
      (mul_le_mul_of_nonneg_right hu (by positivity))
    nlinarith only [h₁,self_nn v,sq_nonneg (v ⬝ᵥ v)]
  linarith only [hd,mul_le_mul_of_nonneg_right ha (self_nn v)]

variable {ι : Type} [Fintype ι]
open RA18.Contact

theorem well_conditioned (A : Frame ι 3) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hs : ∑ i, d i = 1) (hb : Balanced A d) (h6 : Fintype.card ι = 6)
    (h : var (T A d)+6*(1-xx (R A d)) < 3/25) :
    ∃ S : Choice ι 3, ∀ v, 21/20*(v ⬝ᵥ v) ≤ sample A S.val v := by
  classical
  obtain ⟨hl,hp,i,j,k,hij,hik,hjk,ht⟩ := good_triple A d hd hs hb h6 h
  let B : Mat := Matrix.of ![A i,A j,A k]
  have h₁ (a) : 0 < len (B a) := by
    fin_cases a
    · exact hl i
    · exact hl j
    exact hl k
  have h₂ (a) : |errLen (B a)| ≤ 1/2 := by
    fin_cases a
    · exact hp i
    · exact hp j
    exact hp k
  have hB := transpose B (gram_floor B h₁ h₂ ht)
  have hi : i ∉ ({j,k} : Finset ι) := by simp [hij,hik]
  have hj : j ∉ ({k} : Finset ι) := by simp [hjk]
  have hcard : #({i,j,k} : Finset ι) = 3 := by simp [hi,hj]
  refine ⟨⟨{i,j,k},hcard⟩,fun v => (hB v).trans_eq ?_⟩
  rw [sample,sum_insert hi,sum_insert hj,sum_singleton]
  change (∑ i, ((B *ᵥ v) i) * ((B *ᵥ v) i)) = _
  rw [Fin.sum_univ_three,add_assoc]
  simp only [sq]
  rfl

theorem impossible (A : Frame ι 3) (d w : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hs : ∑ i, d i = 1) (hb : Balanced A d) (h6 : Fintype.card ι = 6)
    (h : var (T A d)+6*(1-xx (R A d)) < 3/25)
    (he : ∀ i, mass w * d i = w i) (hm : mass w ≤ 183/200) (hf : Feasible A w) :
    False := by
  obtain ⟨S,hS⟩ := well_conditioned A d hd hs hb h6 h
  obtain ⟨v,hv,hv'⟩ := hf.2.2 S
  have hc : (R A d).IsSymm := by simpa using R_symm A d 1
  have hu := target_bound _ _ (T_normal A d hb) hc (bounds A d hd hs hb) h v
  have hr : mass w • R A d = target A w := by
    rw [R_sum,target,Finset.smul_sum]
    exact sum_congr rfl fun i _ => by rw [smul_smul,he]; rfl
  have ht : Contact.cost A w v = mass w * (v ⬝ᵥ (R A d *ᵥ v)) := by
    rw [←target_value,←hr,smul_mulVec,dotProduct_smul,smul_eq_mul]
  have hn : 0 ≤ mass w := sum_nonneg fun i _ => hf.1 i
  rw [ht] at hv'
  linarith only [hv',hS v,self_pos hv,mul_le_mul_of_nonneg_left hu hn,
      mul_le_mul_of_nonneg_right hm (self_nn v)]

#print axioms well_conditioned
#print axioms impossible
end RA18.Fourth.Spin.Wave

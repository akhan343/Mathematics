module
public import RA18.SpinSixScalar
@[expose] public section
/-! Weighted row selection in a neighborhood of the six icosahedral lines. -/
open Matrix Finset
noncomputable section
namespace RA18.Spin.Six
set_option maxHeartbeats 1500000

variable {ι : Type} [Fintype ι]

structure Patch (U : Frame ι 3) (a c δ : ℝ) : Prop where
  diag : ∀ i, a+2*δ ≤ U i ⬝ᵥ U i ∧ U i ⬝ᵥ U i < 3*(c-δ)
  pair : ∀ i j, i ≠ j → c-δ ≤ |U i ⬝ᵥ U j| ∧ |U i ⬝ᵥ U j| ≤ c+δ

private lemma orient (t : ℝ) : ∃ s : ℝ, |s| = 1 ∧ s*t = |t| := by
  rcases le_total 0 t with h|h
  · exact ⟨1,abs_one,by rw [abs_of_nonneg h,one_mul]⟩
  exact ⟨-1,by norm_num,by rw [abs_of_nonpos h,neg_one_mul]⟩

private lemma positive (d : ℝ) (u x y z : Fin 3 → ℝ)
    (hu : u ⬝ᵥ u < 3*d) (hx : x ⬝ᵥ x < 3*d) (hy : y ⬝ᵥ y < 3*d) (hz : z ⬝ᵥ z < 3*d)
    (hux : d ≤ u ⬝ᵥ x) (huy : d ≤ u ⬝ᵥ y) (huz : d ≤ u ⬝ᵥ z)
    (hxy : d ≤ |x ⬝ᵥ y|) (hxz : d ≤ |x ⬝ᵥ z|) (hyz : d ≤ |y ⬝ᵥ z|) :
    0 ≤ x ⬝ᵥ y ∨ 0 ≤ x ⬝ᵥ z ∨ 0 ≤ y ⬝ᵥ z := by
  by_contra! hn
  rw [abs_of_neg hn.1] at hxy
  rw [abs_of_neg hn.2.1] at hxz
  rw [abs_of_neg hn.2.2] at hyz
  have hh := self_nn (u-x-y-z)
  simp only [sub_dotProduct,dotProduct_sub,dotProduct_comm x u,dotProduct_comm y u,
    dotProduct_comm z u,dotProduct_comm y x,dotProduct_comm z x,dotProduct_comm z y] at hh
  linarith

private theorem undo (A B C p q r s t w u v : ℝ)
    (hs : |s| = 1) (ht : |t| = 1)
    (h : ∀ x y z : ℝ, w*x^2+u*y^2+v*z^2 ≤
      A*x^2+B*y^2+C*z^2+2*(s*p)*x*y+2*(t*q)*x*z+2*(s*(t*r))*y*z) (x y z : ℝ) :
    w*x^2+u*y^2+v*z^2 ≤ A*x^2+B*y^2+C*z^2+2*p*x*y+2*q*x*z+2*r*y*z := by
  have hs' : s^2 = 1 := by rw [← sq_abs,hs,one_pow]
  have ht' : t^2 = 1 := by rw [← sq_abs,ht,one_pow]
  specialize h x (s*y) (t*z)
  rw [mul_pow,mul_pow,hs',ht',one_mul,one_mul] at h
  have hst : s^2*t^2 = 1 := by rw [hs',ht',one_mul]
  have hx := congrArg (fun b => b*p*x*y) hs'
  have hy := congrArg (fun b => b*q*x*z) ht'
  have hz := congrArg (fun b => b*r*y*z) hst
  linarith only [h,hx,hy,hz]

omit [Fintype ι] in
private theorem rows_of_triple (U : Frame ι 3) (w : ι → ℝ)
    (i j k : ι) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : ∀ x y z : ℝ, w i*x^2+w j*y^2+w k*z^2 ≤
      (U i ⬝ᵥ U i)*x^2+(U j ⬝ᵥ U j)*y^2+(U k ⬝ᵥ U k)*z^2+
      2*(U i ⬝ᵥ U j)*x*y+2*(U i ⬝ᵥ U k)*x*z+2*(U j ⬝ᵥ U k)*y*z) :
    ∃ e : Fin 3 ↪ ι, ∀ y : Fin 3 → ℝ,
      (∑ i, w (e i)*(y i)^2) ≤ ((rows U e)ᵀ *ᵥ y) ⬝ᵥ ((rows U e)ᵀ *ᵥ y) := by
  have he : Function.Injective (![i,j,k] : Fin 3 → ι) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hij,hik,hjk,hij.symm,hik.symm,hjk.symm]
  let e : Fin 3 ↪ ι := ⟨![i,j,k],he⟩
  refine ⟨e,fun y => ?_⟩
  let B := rows U e
  have hf : ((Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y)) = y ⬝ᵥ ((B * Bᵀ) *ᵥ y) := by
    rw [← mulVec_mulVec,dotProduct_mulVec y B,← mulVec_transpose]
  have he' (m l) : (B * Bᵀ) m l = B m ⬝ᵥ B l := rfl
  rw [hf,Fin.sum_univ_three]
  simp only [mulVec,dotProduct,Fin.sum_univ_three]
  simp only [he',dotProduct_comm (U j) (U i),dotProduct_comm (U k) (U i),
    dotProduct_comm (U k) (U j),show B 0 = U i from rfl,show B 1 = U j from rfl,
    show B 2 = U k from rfl,show e 0 = i from rfl,show e 1 = j from rfl,show e 2 = k from rfl]
  linarith only [h (y 0) (y 1) (y 2)]

theorem select (U : Frame ι 3) (h6 : Fintype.card ι = 6)
    (a c δ t : ℝ) (h : Parameters a c δ t) (hp : Patch U a c δ)
    (w : ι → ℝ) (hn : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ t) :
    ∃ e : Fin 3 ↪ ι, ∀ y : Fin 3 → ℝ,
      (∑ i, w (e i)*(y i)^2) ≤ ((rows U e)ᵀ *ᵥ y) ⬝ᵥ ((rows U e)ᵀ *ᵥ y) := by
  obtain ⟨i,j,k,l,hij,hik,hil,hjk,hjl,hkl,hj,hk,hl,h₁,h₂,h₃⟩ := four_light h6 w t hn hs
  choose s hσ hσ' using fun j => orient (U i ⬝ᵥ U j)
  let X := fun j => s j • U j
  have he (j) : U i ⬝ᵥ X j = |U i ⬝ᵥ U j| := by
    simp only [X,dotProduct_smul,smul_eq_mul,hσ']
  have hm (j k) : |X j ⬝ᵥ X k| = |U j ⬝ᵥ U k| := by
    simp only [X,smul_dotProduct,dotProduct_smul,smul_eq_mul,abs_mul,hσ,one_mul]
  have hd (j) : X j ⬝ᵥ X j < 3*(c-δ) := by
    have he' : s j ^ 2 = 1 := by rw [← sq_abs,hσ,one_pow]
    simp only [X,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    rw [← mul_assoc,← sq,he',one_mul]
    exact (hp.diag j).2
  have hi (j) (hij : i ≠ j) : c-δ ≤ U i ⬝ᵥ X j := by
    rw [he]; exact (hp.pair _ _ hij).1
  have hpair (j k) (hjk : j ≠ k) : c-δ ≤ |X j ⬝ᵥ X k| := by
    rw [hm]; exact (hp.pair _ _ hjk).1
  have good (j k) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hj : w j ≤ w i)
      (hk : w k ≤ w i) (hb : 3*w i+w j+w k ≤ t) (hz : 0 ≤ X j ⬝ᵥ X k) :
      ∃ e : Fin 3 ↪ ι, ∀ y : Fin 3 → ℝ,
        (∑ i, w (e i)*(y i)^2) ≤ ((rows U e)ᵀ *ᵥ y) ⬝ᵥ ((rows U e)ᵀ *ᵥ y) := by
    have hxy : c-δ ≤ X j ⬝ᵥ X k ∧ X j ⬝ᵥ X k ≤ c+δ := by
      rw [← abs_of_nonneg hz,hm]; exact hp.pair _ _ hjk
    apply rows_of_triple U w i j k hij hik hjk
    apply undo _ _ _ _ _ _ _ _ _ _ _ (hσ j) (hσ k)
    intro x y z
    apply tolerance a c δ t _ _ _ _ _ _ _ _ _ x y z h (hn i) (hn j) (hn k) hj hk hb
      (hp.diag i).1 (hp.diag j).1 (hp.diag k).1
    · rw [hσ']; exact hp.pair _ _ hij
    · rw [hσ']; exact hp.pair _ _ hik
    simpa only [X,smul_dotProduct,dotProduct_smul,smul_eq_mul,mul_left_comm (s k) (s j)] using hxy
  rcases positive _ (U i) (X j) (X k) (X l) (hp.diag i).2 (hd j) (hd k) (hd l)
    (hi j hij) (hi k hik) (hi l hil) (hpair j k hjk) (hpair j l hjl) (hpair k l hkl)
    with hx|hx|hx
  · exact good j k hij hik hjk hj hk h₁ hx
  · exact good j l hij hil hjl hj hl h₂ hx
  exact good k l hik hil hkl hk hl h₃ hx

omit [Fintype ι] in
theorem invertible (U : Frame ι 3) (a c δ : ℝ) (h : Patch U a c δ)
    (ha : 2*c < a) (e : Fin 3 ↪ ι) : (rows U e).det ≠ 0 := by
  let B := rows U e
  have hu (i j : Fin 3) (hij : i ≠ j) (x y : ℝ) :
      0 ≤ 2*(B i ⬝ᵥ B j)*x*y+(c+δ)*(x^2+y^2) := by
    have hp : |B i ⬝ᵥ B j| ≤ c+δ := (h.pair _ _ (e.injective.ne hij)).2
    have hc := (abs_nonneg _).trans hp
    rcases le_total 0 (x*y) with hh|hh
    · linarith only [mul_le_mul_of_nonneg_right (abs_le.mp hp).1 hh,
        mul_nonneg hc (sq_nonneg (x-y))]
    linarith only [mul_le_mul_of_nonpos_right (abs_le.mp hp).2 hh,
      mul_nonneg hc (sq_nonneg (x+y))]
  have hd (i : Fin 3) (x : ℝ) : (a+2*δ)*x^2 ≤ (B i ⬝ᵥ B i)*x^2 :=
    mul_le_mul_of_nonneg_right (h.diag (e i)).1 (sq_nonneg x)
  have hf (y : Fin 3 → ℝ) :
      (a-2*c)*(y ⬝ᵥ y) ≤ y ⬝ᵥ ((B * Bᵀ) *ᵥ y) := by
    have he' (i j) : (B * Bᵀ) i j = B i ⬝ᵥ B j := rfl
    simp only [mulVec,dotProduct,Fin.sum_univ_three]
    simp only [he',dotProduct_comm (B 1) (B 0),dotProduct_comm (B 2) (B 0),
      dotProduct_comm (B 2) (B 1)]
    linarith only [hd 0 (y 0),hd 1 (y 1),hd 2 (y 2),hu 0 1 (by decide) (y 0) (y 1),
      hu 0 2 (by decide) (y 0) (y 2),hu 1 2 (by decide) (y 1) (y 2)]
  intro hz
  have hz' : Bᵀ.det = 0 := (det_transpose B).trans hz
  obtain ⟨y,hy,hy'⟩ := exists_mulVec_eq_zero_iff.mpr hz'
  specialize hf y
  rw [← mulVec_mulVec,hy',mulVec_zero,dotProduct_zero] at hf
  exact (mul_pos (sub_pos.mpr ha) (self_pos hy)).not_ge hf

theorem inverse (U : Frame ι 3) (h6 : Fintype.card ι = 6)
    (a c δ t : ℝ) (h : Parameters a c δ t) (hp : Patch U a c δ) (ha : 2*c < a)
    (w : ι → ℝ) (hn : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ t) :
    ∃ e : Fin 3 ↪ ι, (rows U e).det ≠ 0 ∧ ∀ y : Fin 3 → ℝ,
      ((rows U e)⁻¹ *ᵥ (fun j => Real.sqrt (w (e j)) * y j)) ⬝ᵥ
      ((rows U e)⁻¹ *ᵥ (fun j => Real.sqrt (w (e j)) * y j)) ≤ y ⬝ᵥ y := by
  obtain ⟨e,he⟩ := select U h6 a c δ t h hp w hn hs
  have hd := invertible U a c δ hp ha e
  refine ⟨e,hd,fun y => ?_⟩
  let B := rows U e
  let z := fun j => Real.sqrt (w (e j)) * y j
  let x := B⁻¹ *ᵥ z
  let v := B⁻¹ᵀ *ᵥ x
  have hx : Bᵀ *ᵥ v = x := by
    unfold v
    rw [mulVec_mulVec,← transpose_mul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
        transpose_one,one_mulVec]
  have hv : v ⬝ᵥ z = x ⬝ᵥ x := by
    unfold v
    rw [mulVec_transpose,← dotProduct_mulVec]
  have hy : 2*(v ⬝ᵥ z) ≤ (∑ j, w (e j)*(v j)^2) + y ⬝ᵥ y := by
    unfold dotProduct
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    unfold z
    have h1 := sq_nonneg (Real.sqrt (w (e j))*v j-y j)
    rw [sub_sq,mul_pow,Real.sq_sqrt (hn _)] at h1
    linarith only [h1]
  specialize he v
  rw [hx] at he
  change x ⬝ᵥ x ≤ y ⬝ᵥ y
  linarith only [hy,hv,he]

theorem neighborhood (U : Frame ι 3) (h6 : Fintype.card ι = 6)
    (hd : ∀ i, 49/100 ≤ U i ⬝ᵥ U i ∧ U i ⬝ᵥ U i ≤ 3/5)
    (ho : ∀ i j, i ≠ j → 22/100 ≤ |U i ⬝ᵥ U j| ∧ |U i ⬝ᵥ U j| ≤ 23/100)
    (w : ι → ℝ) (hn : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1) :
    ∃ e : Fin 3 ↪ ι, (rows U e).det ≠ 0 ∧ ∀ y : Fin 3 → ℝ,
      ((rows U e)⁻¹ *ᵥ (fun j => Real.sqrt (w (e j)) * y j)) ⬝ᵥ
      ((rows U e)⁻¹ *ᵥ (fun j => Real.sqrt (w (e j)) * y j)) ≤ y ⬝ᵥ y := by
  apply inverse U h6 (48/100) (225/1000) (5/1000) 1 _ _ (by norm_num) w hn hs
  · constructor <;> norm_num
  constructor
  · intro i
    constructor <;> linarith only [(hd i).1,(hd i).2]
  intro i j hij
  constructor <;> linarith only [(ho i j hij).1,(ho i j hij).2]

theorem icosahedral (U : Frame ι 3) (h6 : Fintype.card ι = 6)
    (hd : ∀ i, U i ⬝ᵥ U i = 1/2)
    (ho : ∀ i j, i ≠ j → (U i ⬝ᵥ U j)^2 = 1/20)
    (w : ι → ℝ) (hn : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 27/25) :
    ∃ e : Fin 3 ↪ ι, (rows U e).det ≠ 0 ∧ ∀ y : Fin 3 → ℝ,
      ((rows U e)⁻¹ *ᵥ (fun j => Real.sqrt (w (e j)) * y j)) ⬝ᵥ
      ((rows U e)⁻¹ *ᵥ (fun j => Real.sqrt (w (e j)) * y j)) ≤ y ⬝ᵥ y := by
  apply inverse U h6 (4998/10000) (2236/10000) (1/10000) (27/25) _ _ (by norm_num) w hn hs
  · constructor <;> norm_num
  constructor
  · intro i
    rw [hd]; norm_num
  intro i j hij
  constructor <;> nlinarith only [sq_abs (U i ⬝ᵥ U j),abs_nonneg (U i ⬝ᵥ U j),ho i j hij]

#print axioms select
#print axioms inverse
#print axioms neighborhood
#print axioms icosahedral
end RA18.Spin.Six

module
public import RA18.SpinDesignMoments
@[expose] public section
/-! Selecting from weighted real projective 2-designs in dimension three. -/
noncomputable section
open Matrix Finset
namespace RA18.Spin.Design
set_option maxHeartbeats 1200000
variable {ι : Type} [Fintype ι]

private lemma axis (w : V) (t : ℝ) (ht : 0 < t) (hw : w ⬝ᵥ w = t) :
    let x := (Real.sqrt t)⁻¹ • w
    x ⬝ᵥ x = 1 ∧ ∀ z : V, (z ⬝ᵥ w)^2 = t*(z ⬝ᵥ x)^2 := by
  have he := Real.sq_sqrt ht.le
  dsimp only
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,hw]
  constructor
  · rw [← mul_assoc,← sq,inv_pow,he,inv_mul_cancel₀ ht.ne']
  intro z
  rw [mul_pow,inv_pow,he,← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul]

private lemma gram (B : Frame (Fin 3) 3)
    (h₀ : B 0 ⬝ᵥ B 0 = 1) (h₁ : B 1 ⬝ᵥ B 1 = 1) (h₂ : B 2 ⬝ᵥ B 2 = 1)
    (h : ∀ x y z : ℝ, x^2 + y^2 + z^2 ≤
      3 * (x^2 + y^2 + z^2 + 2*(B 0 ⬝ᵥ B 1)*x*y +
        2*(B 0 ⬝ᵥ B 2)*x*z + 2*(B 1 ⬝ᵥ B 2)*y*z)) : floorAt 3 B := by
  suffices h : floorAt 3 Bᵀ by simpa using floor_transpose h
  intro y
  have he : ((Bᵀ *ᵥ y) ⬝ᵥ (Bᵀ *ᵥ y)) = y ⬝ᵥ ((B * Bᵀ) *ᵥ y) := by
    rw [← mulVec_mulVec,dotProduct_mulVec y B,← mulVec_transpose]
  rw [Nat.cast_ofNat,he]
  have he' (i j) : (B * Bᵀ) i j = B i ⬝ᵥ B j := rfl
  simp only [mulVec,dotProduct,Fin.sum_univ_three]
  simp only [he',dotProduct_comm (B 1) (B 0),dotProduct_comm (B 2) (B 0),
    dotProduct_comm (B 2) (B 1),h₀,h₁,h₂]
  linarith only [h (y 0) (y 1) (y 2)]

private lemma extend (A : Frame ι 3) (d : ι → ℝ) (h : IsDesign A d)
    (u v : V) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (hp : 0 ≤ u ⬝ᵥ v) (hp' : u ⬝ᵥ v ≤ 9/20)
    (hq : ∀ i, u ⬝ᵥ v ≤ |A i ⬝ᵥ u|) (hr : ∀ i, u ⬝ᵥ v ≤ |A i ⬝ᵥ v|) :
    ∃ k, 0 < d k ∧ |u ⬝ᵥ A k| < 1 ∧ |v ⬝ᵥ A k| < 1 ∧
      ∀ z : V, z ⬝ᵥ z ≤ 3*((u ⬝ᵥ z)^2+(v ⬝ᵥ z)^2+(A k ⬝ᵥ z)^2) := by
  let p := u ⬝ᵥ v
  let x := (Real.sqrt (2*(1+p)))⁻¹ • (u+v)
  let y := (Real.sqrt (2*(1-p)))⁻¹ • (u-v)
  have h₁ : (u+v) ⬝ᵥ (u+v) = 2*(1+p) := by
    simp only [dotProduct_add,add_dotProduct,dotProduct_comm v u,hu,hv]
    unfold p; ring
  have h₂ : (u-v) ⬝ᵥ (u-v) = 2*(1-p) := by
    simp only [dotProduct_sub,sub_dotProduct,dotProduct_comm v u,hu,hv]
    unfold p; ring
  obtain ⟨hx,ha⟩ := axis _ _ (show 0 < 2*(1+p) by unfold p; linarith only [hp]) h₁
  obtain ⟨hy,hb⟩ := axis _ _ (show 0 < 2*(1-p) by unfold p; linarith only [hp']) h₂
  have hc : x ⬝ᵥ y = 0 := by
    simp only [x,y,smul_dotProduct,dotProduct_smul,smul_eq_mul,add_dotProduct,dotProduct_sub,
      dotProduct_comm v u,hu,hv]
    ring
  let a := fun i => (A i ⬝ᵥ x)^2
  let b := fun i => (A i ⬝ᵥ y)^2
  let q := fun i => A i ⬝ᵥ u
  let r := fun i => A i ⬝ᵥ v
  let e := fun i => d i * (1-a i-b i)
  have ha' (i) : (q i+r i)^2 = 2*(1+p)*a i := by
    unfold q r
    rw [← dotProduct_add]
    exact ha _
  have hb' (i) : (q i-r i)^2 = 2*(1-p)*b i := by
    unfold q r
    rw [← dotProduct_sub]
    exact hb _
  obtain ⟨he,ht,hf,hg⟩ := moments A d h x y hx hy hc
  obtain ⟨k,hk,hl⟩ := choose_third e a b q r he ht hf hg p hp hp' hq hr
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) ha' hb'
  have hk' : 0 < d k := by
    by_contra! hz
    have hd := le_antisymm hz (h.nn k)
    simp [e,hd] at hk
  have hs := quadratic p _ _ _ _ hp hp' (ha' k) (hb' k) hl
  unfold q r p at hs
  rw [dotProduct_comm (A k) u,dotProduct_comm (A k) v] at hs
  refine ⟨k,hk',?_,?_,?_⟩
  · rw [abs_lt]
    constructor <;> linarith only [hs 1 0 1,hs 1 0 (-1)]
  · rw [abs_lt]
    constructor <;> linarith only [hs 0 1 1,hs 0 1 (-1)]
  let B : Frame (Fin 3) 3 := Matrix.of ![u,v,A k]
  have hB := gram B hu hv (h.unit k) hs
  intro z
  refine (hB z).trans_eq ?_
  rw [Nat.cast_ofNat]
  change 3*(∑ i, (B *ᵥ z) i * (B *ᵥ z) i) = _
  rw [Fin.sum_univ_three]
  simp only [sq]
  rfl

private lemma orient (t : ℝ) : ∃ s : ℝ, |s| = 1 ∧ s*t = |t| := by
  rcases le_total 0 t with h|h
  · exact ⟨1,abs_one,by rw [abs_of_nonneg h,one_mul]⟩
  exact ⟨-1,by norm_num,by rw [abs_of_nonpos h,neg_one_mul]⟩

theorem triple (A : Frame ι 3) (d : ι → ℝ) (h : IsDesign A d) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ 0 < d k ∧
      (∀ u v, |A i ⬝ᵥ A j| ≤ |A u ⬝ᵥ A v|) ∧
      ∀ z : V, z ⬝ᵥ z ≤ 3*((A i ⬝ᵥ z)^2+(A j ⬝ᵥ z)^2+(A k ⬝ᵥ z)^2) := by
  obtain ⟨i,j,hp',hm⟩ := minimum_pair A d h
  have hij : i ≠ j := by
    intro hij; subst j
    norm_num [h.unit] at hp'
  obtain ⟨s,hs,hσ⟩ := orient (A i ⬝ᵥ A j)
  have hs' : s^2 = 1 := by rw [← sq_abs,hs,one_pow]
  let v := s • A j
  have hv : v ⬝ᵥ v = 1 := by
    simp only [v,smul_dotProduct,dotProduct_smul,smul_eq_mul,h.unit]
    linarith only [hs']
  have he : A i ⬝ᵥ v = |A i ⬝ᵥ A j| := by
    rw [show v = s • A j from rfl,dotProduct_smul,smul_eq_mul,hσ]
  have hr (k) : |A k ⬝ᵥ v| = |A k ⬝ᵥ A j| := by
    unfold v
    rw [dotProduct_smul,smul_eq_mul,abs_mul,hs,one_mul]
  obtain ⟨k,hk,hu,hv',hg⟩ := extend A d h (A i) v (h.unit i) hv
    (he.symm ▸ abs_nonneg (A i ⬝ᵥ A j)) (by rw [he]; exact hp')
    (fun k => by rw [he]; exact hm k i) (fun k => by rw [he,hr]; exact hm k j)
  refine ⟨i,j,k,hij,?_,?_,hk,hm,?_⟩
  · intro hi; subst k
    norm_num [h.unit] at hu
  · intro hj; subst k
    rw [dotProduct_comm,hr,h.unit] at hv'
    norm_num at hv'
  intro z
  specialize hg z
  simpa only [v,smul_dotProduct,smul_eq_mul,mul_pow,hs',one_mul] using hg

theorem select (A : Frame ι 3) (d : ι → ℝ) (h : IsDesign A d) :
    ∃ e : Fin 3 ↪ ι, floorAt 3 (rows A e) := by
  obtain ⟨i,j,k,hij,hik,hjk,_,_,hs⟩ := triple A d h
  have he : Function.Injective (![i,j,k] : Fin 3 → ι) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hij,hik,hjk,hij.symm,hik.symm,hjk.symm]
  let e : Fin 3 ↪ ι := ⟨![i,j,k],he⟩
  refine ⟨e,fun z => (hs z).trans_eq ?_⟩
  rw [Nat.cast_ofNat]
  change _ = 3*(∑ i, (rows A e *ᵥ z) i * (rows A e *ᵥ z) i)
  rw [Fin.sum_univ_three]
  simp only [sq]
  rfl

theorem weighted (A : Frame ι 3) (d : ι → ℝ) (h : IsDesign A d) :
    ∃ e : Fin 3 ↪ ι, ∀ z : V, (∑ i, d i * (A i ⬝ᵥ z)^2) ≤
      ∑ j, (A (e j) ⬝ᵥ z)^2 := by
  obtain ⟨e,he⟩ := select A d h
  refine ⟨e,fun z => ?_⟩
  rw [h.second,div_le_iff₀ (by norm_num : (0:ℝ) < 3),mul_comm]
  simp only [sq]
  simpa only [Nat.cast_ofNat,dotProduct,mulVec,rows,submatrix_apply,id_eq] using he z

theorem uniform {n : ℕ} (hn : 3 < n) (A U : Frame (Fin n) 3)
    (h : IsDesign A (fun _ => 1/(n:ℝ)))
    (hU : ∀ i, U i = Real.sqrt (3/(n:ℝ)) • A i) :
    ∃ e : Fin 3 ↪ Fin n, floorAt n (rows U e) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨e,he⟩ := select A _ h
  refine ⟨e,fun z => (he z).trans_eq ?_⟩
  rw [Nat.cast_ofNat]
  change 3*(∑ j, (A (e j) ⬝ᵥ z)*(A (e j) ⬝ᵥ z)) =
    (n:ℝ)*(∑ j, (U (e j) ⬝ᵥ z)*(U (e j) ⬝ᵥ z))
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hU,smul_dotProduct,smul_eq_mul,← sq (Real.sqrt _ * _),mul_pow,
    Real.sq_sqrt (by positivity)]
  field_simp

#print axioms triple
#print axioms select
#print axioms weighted
#print axioms uniform
end RA18.Spin.Design

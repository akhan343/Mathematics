import KE01.Doubling
import KE01.Output

/-! # Quantitative convergence of inexact shifted and physical solves -/
noncomputable section
open Matrix Finset
namespace KE01.Doubling
open Power Refine Switch
variable {n i L : ℕ} {a b δ κ s ε : ℝ} {G Z A : Mat n} {g q : Vec n → Work (Vec n)}

def lo (κ : ℝ) := 1/(256*κ^2)
def levels (κ : ℝ) (L : ℕ) := depth (lo κ) 256 (2*L)

theorem ends (hk : 1 ≤ κ) : 0 < lo κ ∧ lo κ < 256 := by
  have h : 0 < κ := by linarith
  unfold lo
  constructor
  · positivity
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

theorem levels_bound (hk : 1 ≤ κ) (hL : 10 ≤ L) :
    (2:ℝ)^levels κ L ≤ 409600*L*κ := by
  have h : 0 < κ := by linarith
  have hu := (depth_bounds (ends hk).1 (ends hk).2.le (by omega : 1 ≤ 2*L)).2
  refine hu.trans ?_
  rw [show 256/lo κ = (256*κ)^2 by unfold lo; field_simp,
    Real.sqrt_sq (by positivity)]
  push_cast
  exact le_of_eq (by ring)

theorem levels_le (hk : 1 ≤ κ) (hL : 10 ≤ L) (hk' : κ ≤ 2^L) :
    levels κ L ≤ 4*L := by
  apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
  refine (levels_bound hk hL).trans ?_
  have ht : (L:ℝ) ≤ 2^L := by exact_mod_cast (Nat.lt_two_pow_self (n:=L)).le
  have h : (409600:ℝ) ≤ 2^(2*L) := le_trans (by norm_num : (409600:ℝ) ≤ 2^20)
    (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [show 4*L=2*L+L+L by omega,pow_add,pow_add]
  gcongr

def precise (L : ℕ) (Z : Mat n) (q : Vec n → Work (Vec n)) : Prop :=
  ∀ v, len2 ((q v).val - Z *ᵥ v) ≤ (1 / (2:ℝ)^(1000*L))^2 * len2 v

theorem linear_energy (hg : G.PosDef) (h : ∀ x, en G x ≤ b*len2 x) (x : Vec n) :
    len2 (G *ᵥ x) ≤ b*en G x := by
  have ht := en_nn hg (b • x - G *ᵥ x)
  have hz (y : Vec n) : x ⬝ᵥ (G *ᵥ y) = (G *ᵥ x) ⬝ᵥ y := by
    rw [dotProduct_mulVec,← mulVec_transpose,(isHermitian_iff_isSymm.mp hg.isHermitian).eq]
  by_cases hb : 0 < b
  · simp only [en,mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,smul_dotProduct,
      dotProduct_smul,smul_eq_mul,hz] at ht
    have hu := h (G *ᵥ x)
    unfold en len2 at hu ⊢
    rw [hz]
    apply le_of_mul_le_mul_left _ hb
    linarith only [hu,ht]
  · have hu := h x
    have hw := h (G *ᵥ x)
    have ht' : en G (G *ᵥ x) = 0 := le_antisymm
      (hw.trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hb) (len2_nonneg _))) (en_nn hg _)
    have h0 : G *ᵥ x = 0 := by
      by_contra hx
      have h1 : 0 < en G (G *ᵥ x) := by simpa [en] using hg.dotProduct_mulVec_pos hx
      linarith
    simp [en,len2,h0]


theorem precise_close (hg : G.PosDef) (h : ∀ x, en G x ≤ 2^(3*L)*len2 x)
    (hk : 1 ≤ κ) (hq : precise L Z q) :
    Close G (lo κ) 256 Z q (1/2^(1000*L)) := by
  have hp := (ends hk).1
  have he : (2/(256 + lo κ))^2 ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    linarith
  intro x
  rw [en_scale]
  refine (mul_le_of_le_one_left (en_nn hg _) he).trans ((h _).trans ?_)
  rw [len2_sub_comm]
  refine (mul_le_mul_of_nonneg_left ((hq _).trans (mul_le_mul_of_nonneg_left
    (linear_energy hg h x) (by positivity))) (by positivity)).trans ?_
  have hx := en_nn hg x
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hx
  field_simp
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem target_roundoff (hi : i ≤ 4*L) (hl : 10 ≤ L) :
    64^i * (1/(2:ℝ)^(1000*L)) ≤ 1 ∧
    2*(64^i*(1/(2:ℝ)^(1000*L))) + 2*(1/(2:ℝ)^(200*(2*L)))^2 ≤
      (1/(2:ℝ)^(200*L))^2 := by
  rw [show (64:ℝ)=2^6 by norm_num,←pow_mul]
  have h₁ : (2:ℝ)^(6*i)*(1/2^(1000*L)) ≤ (1/2^(200*L))^2 / 4 := by
    field_simp
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul,←pow_add,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h₂ : ((1:ℝ)/2^(200*(2*L)))^2 ≤ (1/2^(200*L))^2 / 4 := by
    field_simp
    rw [show (4:ℝ) = 2^2 by norm_num,←pow_mul,←pow_mul,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h₃ : ((1:ℝ)/2^(200*L))^2 ≤ 1 := pow_le_one₀ (by positivity)
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (one_le_pow₀ (by norm_num)) |>.trans
      (by norm_num))
  constructor <;> linarith only [h₁,h₂,h₃]

def accel (g q : Vec n → Work (Vec n)) (κ : ℝ) (L : ℕ) :=
  solve g q (lo κ) 256 (levels κ L)

theorem reduction (hg : G.PosDef) (hz : Z.PosDef) (h : Interval G Z (lo κ) 256)
    (hk : 1 ≤ κ) (hL : 10 ≤ L) (hk' : κ ≤ 2^L)
    (hn : ∀ x, en G x ≤ 2^(3*L)*len2 x)
    (hg' : ∀ x, (g x).val = G *ᵥ x)
    (hq : precise L Z q) (x : Vec n) :
    en G (x - (accel g q κ L (G *ᵥ x)).val) ≤
      (1/2^(200*L))^2*en G x := by
  have hd := levels_le hk hL hk'
  obtain ⟨ha,hb⟩ := ends hk
  have hr := target_roundoff hd hL
  exact (energy hg hz ha hb h hg' (by positivity) (precise_close hg hn hk hq) _ _
    (by omega : 1 ≤ 2*L) hr.1 (depth_bounds ha hb.le (by omega)).1 x).trans
      (mul_le_mul_of_nonneg_right hr.2 (en_nn hg x))

open Recursive

def apply (A : Mat n) (q : Vec n → Work (Vec n)) (s κ : ℝ) (L : ℕ) :=
  accel (gram A s).eval q κ L

theorem shifted (hs : 0 < s) (hz : Z.PosDef)
    (h : Interval (primal A s) Z (lo κ) 256)
    (hk : 1 ≤ κ) (hL : 10 ≤ L) (hk' : κ ≤ 2^L)
    (hn : ∀ x, en (primal A s) x ≤ 2^(3*L)*len2 x)
    (hq : precise L Z q) (v : Vec n) :
    len2 (s • (apply A q s κ L v).val - s • ((primal A s)⁻¹ *ᵥ v)) ≤
      (1/2^(200*L))^2*len2 v := by
  let G := primal A s
  let x := G⁻¹ *ᵥ v
  let y := (apply A q s κ L v).val
  have hg : G.PosDef := primal_pos A hs
  have hx : G *ᵥ x = v := by
    unfold x
    rw [mulVec_mulVec,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hg.isUnit),one_mulVec]
  have hu : ∀ w, s*len2 w ≤ en G w := by
    intro w
    rw [en,primal_form,Stack.ridge]
    exact le_add_of_nonneg_left (len2_nonneg _)
  have hy : en G (x-y) ≤ (1/2^(200*L))^2*en G x := by
    have hr := reduction hg hz h hk hL hk' hn (gram_valid A s).1 hq x
    rw [hx] at hr
    exact hr
  have hv : s * en G x ≤ len2 v := by
    have ht := mul_le_mul_of_nonneg_left (hu x) hs.le
    have he := len2_nonneg (v - s • x)
    rw [en,hx] at ht ⊢
    simp only [len2,sub_dotProduct,dotProduct_sub,dotProduct_smul,smul_dotProduct,smul_eq_mul,
      dotProduct_comm v x] at he ht ⊢
    linarith
  change len2 (s • y - s • x) ≤ _
  rw [len2_sub_comm,← smul_sub,show len2 (s • (x-y)) = s*(s*len2 (x-y)) by
    simp only [len2,dotProduct_smul,smul_dotProduct,smul_eq_mul]]
  refine (mul_le_mul_of_nonneg_left ((hu _).trans hy) hs.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

theorem physical (hA : IsUnit A.det) (hz : Z.PosDef)
    (h : Interval (primal A 0) Z (lo κ) 256)
    (hk : 1 ≤ κ) (hL : 10 ≤ L) (hk' : κ ≤ 2^L)
    (hn : ∀ x, en (primal A 0) x ≤ 2^(3*L)*len2 x)
    (hq : precise L Z q) (he : 1/2^(200*L) ≤ ε) (b : Vec n) :
    len2 (A *ᵥ (apply A q 0 κ L (Aᵀ *ᵥ b)).val - b) ≤ ε^2 * len2 b := by
  let G := primal A 0
  let x := A⁻¹ *ᵥ b
  have hx : A *ᵥ x = b := by unfold x; rw [mulVec_mulVec,mul_nonsing_inv _ hA,one_mulVec]
  have hg : G.PosDef := by
    simpa [G,primal] using PosDef.conjTranspose_mul_self A
      (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det A).mpr hA))
  have h1 : G *ᵥ x = Aᵀ *ᵥ b := by simp [G,primal,← mulVec_mulVec,hx]
  have h2 (v : Vec n) : en G v = len2 (A *ᵥ v) := by simp [en,G,primal_form,Stack.ridge]
  have hr := reduction hg hz h hk hL hk' hn (gram_valid A 0).1 hq x
  rw [h1,h2,h2,mulVec_sub,hx,len2_sub_comm] at hr
  exact hr.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he _) (len2_nonneg _))

#print axioms physical
#print axioms shifted
end KE01.Doubling

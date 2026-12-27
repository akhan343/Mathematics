module
public import RA18.Coherence
@[expose] public section
/-! The coherence constant is optimal for the five-direction statement. -/
open Matrix Finset
noncomputable section
namespace RA18.Coherence

def family (e : ℝ) : Fin 5 → Fin 3 → ℝ := ![
  ![Real.sqrt ((1+e)/2),  Real.sqrt ((1-e)/2), 0],
  ![Real.sqrt ((1+e)/2), -Real.sqrt ((1-e)/2), 0],
  ![0, -Real.sqrt (2/3), Real.sqrt (1/3)],
  ![-Real.sqrt (2/3+e), 0,  Real.sqrt (1/3-e)],
  ![-Real.sqrt (2/3+e), 0, -Real.sqrt (1/3-e)]]

namespace Limit

def a (e : ℝ) := Real.sqrt ((1+e)/2) * Real.sqrt (2/3+e)
def b (e : ℝ) := Real.sqrt ((1-e)/2) * Real.sqrt (2/3)
def t (e : ℝ) := Real.sqrt (1/3) * Real.sqrt (1/3-e)
def w (e : ℝ) := 1/3+2*e

def pair (e : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, e, -b e, -a e, -a e;
    e, 1, b e, -a e, -a e;
    -b e, b e, 1, t e, -t e;
    -a e, -a e, t e, 1, w e;
    -a e, -a e, -t e, w e, 1]

variable {e : ℝ} (he : 0 < e) (hs : e < 1/12)
include he hs

set_option maxHeartbeats 1200000 in
lemma eval (i j : Fin 5) : family e i ⬝ᵥ family e j = pair e i j := by
  have p1 := Real.sq_sqrt (show 0 ≤ (1+e)/2 by linarith)
  have p2 := Real.sq_sqrt (show 0 ≤ (1-e)/2 by linarith)
  have p3 := Real.sq_sqrt (show (0:ℝ) ≤ 2/3 by norm_num)
  have p4 := Real.sq_sqrt (show (0:ℝ) ≤ 1/3 by norm_num)
  have p5 := Real.sq_sqrt (show 0 ≤ 2/3+e by linarith)
  have p6 := Real.sq_sqrt (show 0 ≤ 1/3-e by linarith)
  unfold family pair a b t w
  generalize Real.sqrt ((1+e)/2) = A at *
  generalize Real.sqrt ((1-e)/2) = B at *
  generalize Real.sqrt ((2:ℝ)/3) = C at *
  generalize Real.sqrt ((1:ℝ)/3) = D at *
  generalize Real.sqrt (2/3+e) = E at *
  generalize Real.sqrt (1/3-e) = F at *
  fin_cases i <;> fin_cases j <;> simp [dotProduct,Fin.sum_univ_three]
    <;> linarith only [p1,p2,p3,p4,p5,p6]

lemma data :
    (a e)^2 = (1+e)*(2/3+e)/2 ∧ (b e)^2 = (1-e)/3 ∧
    (t e)^2 = 1/9-e/3 ∧ w e = 1/3+2*e := by
  refine ⟨?_,?_,?_,rfl⟩
  · unfold a
    rw [mul_pow,Real.sq_sqrt (by linarith),Real.sq_sqrt (by linarith)]
    ring
  · unfold b
    rw [mul_pow,Real.sq_sqrt (by linarith),Real.sq_sqrt (by norm_num)]
    ring
  unfold t
  rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by linarith)]
  ring

lemma close (i j : Fin 5) (hij : i ≠ j) :
    |family e i ⬝ᵥ family e j| ≤ cap+e := by
  rw [eval he hs]
  obtain ⟨ha,hb,ht,hw⟩ := data he hs
  have hcap : 3*cap^2 = 1 := Sharp.csq
  have hc : 57/100 < cap := Sharp.clo
  have ha' : |a e| ≤ cap+e := by nlinarith only [sq_abs (a e),ha,hcap,hc,he,mul_lt_mul_of_pos_right hc he]
  have hb' : |b e| ≤ cap+e := by nlinarith only [sq_abs (b e),hb,hcap,hc,he,mul_lt_mul_of_pos_right hc he]
  have ht' : |t e| ≤ cap+e := by nlinarith only [sq_abs (t e),ht,hcap,hc,he,mul_lt_mul_of_pos_right hc he]
  have hw' : |w e| ≤ cap+e := abs_le.mpr ⟨by linarith,by linarith⟩
  have he' : |e| ≤ cap+e := by rw [abs_of_pos he]; linarith
  fin_cases i <;> fin_cases j <;> simp [pair] at hij ⊢ <;> assumption

lemma mixed :
    4/9 < (a e)^2 + (b e)^2 + (t e)^2 - 3*a e*b e*t e := by
  obtain ⟨ha,hb,ht,_⟩ := data he hs
  have hab : (a e)^2*(b e)^2 ≤ (1/3)*(2/3+e)/2 := by
    rw [ha,hb]
    linarith only [mul_nonneg (sq_nonneg e) (show 0 ≤ 2/3+e by linarith)]
  have hall := mul_le_mul_of_nonneg_right hab (sq_nonneg (t e))
  have hval : (3*a e*b e*t e)^2 ≤ (1/3)^2 := by
    have hh : (1/3)*(2/3+e)/2 * (t e)^2 ≤ 1/81 := by
      rw [ht]
      linarith only [he,sq_nonneg e]
    linarith only [hall,hh]
  have hh : 3*a e*b e*t e ≤ 1/3 := by nlinarith only [hval]
  linarith only [ha,hb,ht,hh,he,sq_nonneg e]

lemma small :
    4/9 < e^2 + 2*(b e)^2 - 3*e*(b e)^2 ∧
    4/9 < e^2 + 2*(a e)^2 - 3*e*(a e)^2 := by
  obtain ⟨ha,hb,_⟩ := data he hs
  have h1 : 4/9 < e^2 + 2*(b e)^2 - 3*e*(b e)^2 := by
    rw [hb]
    linarith only [hs,sq_nonneg e]
  have h2 : (b e)^2 ≤ (a e)^2 := by linarith only [ha,hb,he,sq_nonneg e]
  exact ⟨h1,by linarith only [h1,mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2-3*e by linarith)]⟩

lemma last :
    4/9 < 2*(t e)^2 + (w e)^2 + 3*(t e)^2*w e ∧
    4/9 < 2*(a e)^2 + (w e)^2 - 3*(a e)^2*w e := by
  obtain ⟨ha,_,ht,hw⟩ := data he hs
  constructor
  · rw [ht,hw]
    linarith only [he,sq_nonneg e]
  have h1 : 0 < 2/3-w e := by linarith only [hw,hs]
  have h2 : 0 < 3*(a e)^2-2/3-w e := by linarith only [ha,hw,he,sq_nonneg e]
  linarith only [mul_pos h1 h2]

lemma positive : 4/9 < (a e)^2 + (b e)^2 + (t e)^2 + 3*a e*b e*t e := by
  have h : 0 ≤ a e * b e * t e := by unfold a b t; positivity
  linarith only [mixed he hs,h]

lemma positive_small : 4/9 < e^2 + 2*(b e)^2 + 3*e*(b e)^2 := by
  linarith only [(small he hs).1,mul_nonneg he.le (sq_nonneg (b e))]

set_option maxHeartbeats 3000000 in
lemma strict (i j l : Fin 5) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    4/9 < defect (family e i ⬝ᵥ family e j) (family e i ⬝ᵥ family e l)
      (family e j ⬝ᵥ family e l) := by
  rw [eval he hs,eval he hs,eval he hs]
  have hh := positive he hs
  have hm := mixed he hs
  have hp := positive_small he hs
  obtain ⟨h1,h2⟩ := small he hs
  obtain ⟨h3,h4⟩ := last he hs
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [pair,defect] at hij hil hjl ⊢ <;> linarith only [hh,hm,hp,h1,h2,h3,h4]

lemma unit (i : Fin 5) : family e i ⬝ᵥ family e i = 1 := by
  rw [eval he hs]
  fin_cases i <;> rfl

end Limit

private lemma converse {B : Frame (Fin 3) 3} (hu : ∀ i, B i ⬝ᵥ B i = 1)
    (h : floorAt 3 B) :
    defect (B 0 ⬝ᵥ B 1) (B 0 ⬝ᵥ B 2) (B 1 ⬝ᵥ B 2) ≤ 4/9 := by
  have he : ((3:ℝ) • (B * Bᵀ) - 1).PosSemidef := by
    have hh := (projection_iff B (Function.Embedding.refl _)).mpr
      (by rw [Fintype.card_fin]; exact h)
    rw [Fintype.card_fin,Nat.cast_ofNat] at hh
    exact hh
  have hd := he.det_nonneg
  rw [det_fin_three] at hd
  have pp (i j) : (B * Bᵀ) i j = B i ⬝ᵥ B j := rfl
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,pp,hu,Matrix.one_apply,
    dotProduct_comm (B 1) (B 0),dotProduct_comm (B 2) (B 0),dotProduct_comm (B 2) (B 1)] at hd
  norm_num at hd
  unfold defect
  linarith only [hd]

private lemma no_selection {u : Fin 5 → Fin 3 → ℝ} (hu : ∀ i, u i ⬝ᵥ u i = 1)
    (hf : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → 4/9 < defect (u i ⬝ᵥ u j) (u i ⬝ᵥ u l) (u j ⬝ᵥ u l))
    (f : Fin 3 ↪ Fin 5) : ¬ floorAt 3 (rows (Matrix.of u) f) := by
  intro h
  have hd := hf (f 0) (f 1) (f 2)
    (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
  exact hd.not_ge (converse (B := rows (Matrix.of u) f) (fun i => hu (f i)) h)

theorem limit_family {e : ℝ} (he : 0 < e) (hs : e < 1/12) :
    (∀ i, family e i ⬝ᵥ family e i = 1) ∧
    (∀ i j, i ≠ j → |family e i ⬝ᵥ family e j| ≤ cap + e) ∧
    ∀ f : Fin 3 ↪ Fin 5, ¬ floorAt 3 (rows (Matrix.of (family e)) f) := by
  exact ⟨Limit.unit he hs,Limit.close he hs,no_selection (Limit.unit he hs) (Limit.strict he hs)⟩

/-- Any larger coherence threshold allows five directions failing every triple. -/
theorem sharp (s : ℝ) (hs : cap < s) :
    ∃ u : Fin 5 → Fin 3 → ℝ, (∀ i, u i ⬝ᵥ u i = 1) ∧
      (∀ i j, i ≠ j → |u i ⬝ᵥ u j| ≤ s) ∧
      ∀ f : Fin 3 ↪ Fin 5, ¬ floorAt 3 (rows (Matrix.of u) f) := by
  let e := min (1/24) (s-cap)
  have h1 : 0 < e := lt_min (by norm_num) (sub_pos.mpr hs)
  have h2 : e < 1/12 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨hu,hc,hf⟩ := limit_family h1 h2
  have hh : e ≤ s-cap := min_le_right _ _
  exact ⟨family e,hu,fun i j hij => (hc i j hij).trans (by linarith only [hh]),hf⟩

end RA18.Coherence

#print axioms RA18.Coherence.limit_family
#print axioms RA18.Coherence.sharp


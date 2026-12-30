import KE01.Operator
import KE01.RefineKernel

/-! Recursive construction of compressed and raw inverse maps. The
recursion stores functions, not dense realizations of the maps. -/
noncomputable section
open Matrix Finset
namespace KE01.Recursive
open Switch Power
variable {m n r d t j L : ℕ} {u v g : ℝ}

def degree (g : ℝ) (L : ℕ) := Refine.degree (1/(2*128*g)) (2*128) L

def improve (G Q : Code n) (g : ℝ) (L : ℕ) : Code n :=
  let a := 1/(2*128*g)
  let b : ℝ := 2*128
  let m := degree g L
  ⟨Refine.op G.mat Q.mat a b m, Refine.kernel G.eval Q.eval a b m,
    (m+1)*(G.cost+Q.cost+16*n+32)⟩

theorem improve_valid {G Q : Code n} (hg : 1 ≤ g) (hG : G.Valid) (hQ : Q.Valid) (L : ℕ) :
    (improve G Q g L).Valid := by
  have hw := Refine.endpoints (by norm_num : (1:ℝ) ≤ 128) hg
  constructor <;> intro x
  · exact Refine.kernel_spec hw.1 hw.2 hG.1 hQ.1 x
  · exact Refine.kernel_cost hG.2 hQ.2 x

theorem improve_accurate {G Q : Code n} {H : Mat n} (hG : G.mat.PosDef) (hH : H.PosDef)
    (hg : 1 ≤ g) (hL : 1 ≤ L) (hq : Accurate H Q.mat (1/4)) (h : Pair G.mat H g) :
    Accurate G.mat (improve G Q g L).mat (theta L) :=
  Refine.of_comparison hG hH (by norm_num : (1:ℝ) ≤ 128) hg hL hq h

def descend (A : Stack.Rect m n) (F : Stack.Rect r n) (C : Stack.Rect r t)
    (u v : ℝ) (L : ℕ) (q : Code t) : Code n :=
  let z := side C v q
  let y := improve (gram Fᵀ v) z 1 L
  let x := side Fᵀ v y
  improve (gram A u) x (v/u) L

variable {A : Stack.Rect m n} {F : Stack.Rect r n} {C : Stack.Rect r t} {q : Code t}

theorem descend_valid (A : Stack.Rect m n) (F : Stack.Rect r n) (C : Stack.Rect r t)
    (hu : 0 < u) (huv : u ≤ v) (L : ℕ) (h : q.Valid) :
    (descend A F C u v L q).Valid := by
  have hv := hu.trans_le huv
  exact improve_valid ((one_le_div hu).mpr huv) (gram_valid _ _)
    (side_valid Fᵀ hv (improve_valid le_rfl (gram_valid _ _) (side_valid C hv h) L)) L

theorem descend_accurate (hs : Scale d L j u) (huv : u ≤ v) (hc : SizeBound C d)
    (hf : SizeBound F d) (hq : Accurate (primal C v) q.mat (theta L))
    (h : Match A F C u v) :
    Accurate (primal A u) (descend A F C u v L q).mat (theta L) := by
  have hu := hs.positive
  have hv := hu.trans_le huv
  have hz := side_accurate (hs.increase huv) hc hq
  have hy : Accurate (dual F v)
      (improve (gram Fᵀ v) (side C v q) 1 L).mat (theta L) := by
    have e : (gram Fᵀ v).mat = dual F v := primal_transpose F v
    rw [← e]
    exact improve_accurate (e.symm ▸ dual_pos F hv) (dual_pos C hv)
      le_rfl hs.budget hz (e.symm ▸ h.2)
  have hx := back_accurate (hs.increase huv) hf hy
  exact improve_accurate (G := gram A u) (primal_pos A hu) (primal_pos F hv)
    ((one_le_div hu).mpr huv) hs.budget hx h.1

theorem degree_estimate (hL : 1 ≤ L) (hg : 1 ≤ g) :
    ((degree g L:ℝ)+1) ≤ 110000 * L * Real.sqrt g := by
  have he := Refine.endpoints (by norm_num : (1:ℝ) ≤ 128) hg
  have h := (Refine.degree_bounds he.1 he.2 L).2
  have hs : 2*128/(1/(2*128*g)) = (256:ℝ)^2*g := by rw [one_div, div_inv_eq_mul]; ring
  rw [hs, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at h
  have ht : (1:ℝ) ≤ L := by exact_mod_cast hL
  unfold degree
  linarith [one_le_mul_of_one_le_of_one_le ht (Real.one_le_sqrt.mpr hg)]


def footprint (A : Stack.Rect m n) (F : Stack.Rect r n) :=
  1 + m + r + n + nnz A + nnz F

theorem descend_slots {w W : ℕ} (hw : footprint A F ≤ w) (hW : nnz C ≤ W) :
    (descend A F C u v L q).cost + w ≤
      128 * (degree (v/u) L+1) * (degree 1 L+1) * (q.cost + W + w) := by
  let Z := q.cost + W + w
  let h := degree 1 L + 1
  let b := degree (v/u) L + 1
  have hz : Z ≤ h*Z := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have ho : h*Z ≤ b*(h*Z) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  unfold footprint at hw
  have h₁ : 4*nnz F + 2*r + (q.cost + 4*nnz C + 2*r + 1) + 16*r + 32 ≤ 48*Z := by
    unfold Z; omega
  have hm := Nat.mul_le_mul_left h h₁
  rw [mul_left_comm h 48] at hm
  have hn : w ≤ Z := Nat.le_add_left _ _
  dsimp only [descend, improve, gram, side]
  rw [nnz_trans]
  rw [mul_assoc (128 * _), mul_assoc 128]
  have ha : 4*nnz A + 2*n + (h*(4*nnz F + 2*r + (q.cost + 4*nnz C + 2*r + 1) +
      16*r + 32) + 4*nnz F + 2*n + 1) + 16*n + 32 ≤ 127*(h*Z) := by omega
  have hp := Nat.mul_le_mul_left b ha
  rw [mul_left_comm b 127] at hp
  dsimp only [h,b,Z] at *
  omega

/-- The arithmetic estimate on one transition is unconditional on the spectral
approximations. Only its dimensions, nonzero counts and shifts matter. -/
theorem descend_work {w W B : ℕ} (hw : footprint A F ≤ w) (hW : nnz C ≤ W)
    (hu : 0 < u) (huv : u ≤ v) (hL : 1 ≤ L)
    (hb : (2000000*L)^2 ≤ B) :
    ((descend A F C u v L q).cost:ℝ) + w ≤
      B * Real.sqrt (v/u) * ((q.cost:ℝ) + W + w) := by
  have hh := degree_estimate hL ((one_le_div hu).mpr huv)
  have ht := degree_estimate hL le_rfl
  rw [Real.sqrt_one, mul_one] at ht
  have he := Nat.cast_le (α := ℝ) |>.mpr (descend_slots
    (q := q) (u := u) (v := v) (L := L) hw hW)
  push_cast at he
  have hbase : (2000000*(L:ℝ))^2 ≤ B := by exact_mod_cast hb
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  calc
    _ ≤ 128 * (110000 * L * Real.sqrt (v/u)) * (110000 * L) := by gcongr
    _ = (128*110000^2 * (L:ℝ)^2) * Real.sqrt (v/u) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (L:ℝ)]) (by positivity)

end KE01.Recursive

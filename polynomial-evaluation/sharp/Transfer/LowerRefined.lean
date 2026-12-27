module
public import Transfer.LowerDeficit

/-!
# Rounding the tapered construction with a smaller reserve

Use the geometry and exact-evaluation theorem of Xu and Wang at a
different set of integer parameters. Put T = log₂ m and V = log₂ T.
Use s = floor(T+V) - 9 layers and five additional binary cuts.
Reserving m/(32T³) gates absorbs all construction overheads and the
loss of a whole unused group. The full degree guarantee then has
deficit at most m²/s.
-/

@[expose] public noncomputable section
namespace MF25.Retune
open Polynomial Filter MultiplicationBudget
open SecondTerm TaperedConstruction TaperedConstruction.Geometric
open scoped Topology

/-- Available large-budget inequalities. -/
structure Wide (m : ℕ) : Prop extends Window m where
  offset : 13 ≤ V m
  log_le : V m ≤ T m
  slack : (2:ℝ)^40 * T m ^ 9 ≤ m

theorem wide_eventually : ∀ᶠ m : ℕ in atTop, Wide m := by
  have hv : Tendsto V atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ)<2)).comp T_atTop
  have hn : Tendsto (fun m => V m / T m) atTop (𝓝 0) := by
    simpa only [Function.comp_def,pow_one,one_mul,add_zero,V] using
      (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero).comp T_atTop
  filter_upwards [window_eventually,hv.eventually_ge_atTop 13,hn.eventually (gt_mem_nhds zero_lt_one),
    (BudgetAsymptotics.Segment.negligible_power 9).eventually
      (gt_mem_nhds (show (0:ℝ) < 1/2^40 by norm_num))] with m w off log slack
  have mp : 0 < (m:ℝ) := by exact_mod_cast w.positive
  have hh := (div_lt_iff₀ mp).mp slack
  exact ⟨w,off,by simpa using ((div_lt_iff₀ w.t_pos).mp log).le,by linarith only [hh]⟩

def depth (m : ℕ) := layers m + 11
def split (m : ℕ) := cuts m + 5
def block (m : ℕ) := (2:ℕ)^split m
def size (m : ℕ) := (depth m+1)*block m + 1
def spare (m : ℕ) : ℝ := (m:ℝ) / (32*T m^3)
def count (m : ℕ) := ⌊((m:ℝ)-spare m) / size m⌋₊
def width (m : ℕ) := count m * block m
def spent (m : ℕ) := count m * size m

theorem spent_cost (m : ℕ) : spent m = totalCost (count m) (depth m) (split m) := by
  rw [spent,size,block,totalCost]
  ring

theorem spent_width (m : ℕ) : spent m = (depth m+1)*width m + count m := by
  rw [spent_cost,totalCost,width,block]

namespace Wide
variable {m : ℕ} (w : Wide m)
include w

theorem depth_eq : depth m = ⌊T m + V m⌋₊ - 9 := by
  have h : 20 ≤ ⌊T m + V m⌋₊ := Nat.le_floor (by push_cast; linarith [w.large,w.offset])
  unfold depth layers
  omega

theorem depth_high : T m + 3 ≤ (depth m:ℝ) := by
  rw [depth]; push_cast
  linarith [w.floor,w.offset]

theorem depth_low : (depth m:ℝ) + 1 ≤ 2*T m := by
  have h : 20 ≤ ⌊T m + V m⌋₊ := Nat.le_floor (by push_cast; linarith [w.large,w.offset])
  have f := Nat.floor_le (show 0 ≤ T m + V m by linarith [w.large,w.offset])
  rw [depth,layers,Nat.cast_add,Nat.cast_sub h]
  push_cast
  linarith [w.log_le]

theorem block_range :
    2*T m^4 ≤ (block m:ℝ) ∧ (block m:ℝ) ≤ 64*T m^4 := by
  have eq : block m = pieces m * 32 := by rw [block,split,pieces,pow_add]; rfl
  rw [eq]
  push_cast
  constructor <;> linarith [w.pieces_lower,w.pieces_upper]

theorem size_small : (size m:ℝ) ≤ spare m := by
  have ht := w.t_pos
  have h := mul_le_mul w.depth_low w.block_range.2 (by positivity) (by positivity)
  have hu : (size m:ℝ) ≤ 129*T m^5 := by
    rw [size]
    push_cast
    linarith only [h,one_le_pow₀ (n:=5) w.t_one]
  rw [spare,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hu (pow_nonneg ht.le 3), w.slack,
    pow_le_pow_right₀ w.t_one (show 8 ≤ 9 by decide),pow_nonneg ht.le 8]

theorem spare_small : 8*spare m*T m ≤ (m:ℝ) := by
  have ht := w.t_pos
  rw [spare,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ w.t_one (show 1 ≤ 3 by decide)) (Nat.cast_nonneg (α:=ℝ) m),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) ht.le]

theorem spare_pos : 0 < spare m := by
  have hm := w.positive
  have ht := w.t_pos
  unfold spare
  positivity

theorem spent_bounds :
    (m:ℝ) - 2 * spare m ≤ spent m ∧ (spent m:ℝ) ≤ (m:ℝ) - spare m := by
  have hc : (0:ℝ) < size m := by unfold size; positivity
  have hn : 0 ≤ (m:ℝ) - spare m := by
    linarith only [w.spare_small,mul_le_mul_of_nonneg_left w.t_one w.spare_pos.le,w.spare_pos]
  have h := (le_div_iff₀ hc).mp (Nat.floor_le (div_nonneg hn hc.le))
  have h' := (div_lt_iff₀ hc).mp (Nat.lt_floor_add_one (((m:ℝ)-spare m) / size m))
  rw [spent,Nat.cast_mul,count]
  exact ⟨by linarith only [h',w.size_small],h⟩

theorem spent_range : (m:ℝ) ≤ 2 * spent m ∧ (spent m:ℝ) ≤ m := by
  constructor <;> linarith only [w.spent_bounds.1,w.spent_bounds.2,w.spare_small,
    mul_le_mul_of_nonneg_left w.t_one w.spare_pos.le,w.spare_pos]

theorem count_pos : 0 < count m := by
  have hm : (0:ℝ) < m := by exact_mod_cast w.positive
  have hs : (0:ℝ) < spent m := by linarith [w.spent_range.1]
  exact Nat.pos_of_mul_pos_right (show 0 < spent m by exact_mod_cast hs)

theorem width_small : ((depth m:ℝ)+1)*width m ≤ m := by
  have h : spent m ≤ m := by exact_mod_cast w.spent_range.2
  rw [spent_width] at h
  exact_mod_cast (show (depth m + 1) * width m ≤ m by omega)

theorem width_large : (m:ℝ)*T m ≤ (width m:ℝ) * (depth m:ℝ)^2 := by
  have ht := w.t_pos
  have hpos := Nat.cast_nonneg (α:=ℝ) (width m)
  have hc : (count m:ℝ) ≤ width m := by
    exact_mod_cast Nat.le_mul_of_pos_right (count m) (by unfold block; positivity)
  have hu : (spent m:ℝ) ≤ ((depth m:ℝ)+2)*width m := by
    rw [spent_width]
    push_cast
    linarith only [hc]
  have hl : (m:ℝ) ≤ 4 * depth m * (width m:ℝ) := by
    linarith only [w.spent_range.1,hu,mul_le_mul_of_nonneg_right w.depth_high hpos,
      mul_nonneg ht.le hpos,hpos]
  have h : ((depth m:ℝ)+2)*T m + depth m ≤ (depth m:ℝ)^2 := by
    nlinarith only [w.depth_high,mul_le_mul_of_nonneg_right w.depth_high
      (Nat.cast_nonneg (α:=ℝ) (depth m))]
  linarith only [mul_le_mul_of_nonneg_right w.spent_bounds.1 ht.le,
    mul_le_mul_of_nonneg_right hu ht.le,mul_le_mul_of_nonneg_right h hpos,
    hl,w.spare_small]

theorem depth_power :
    512 * (2:ℝ)^depth m ≤ m*T m ∧ (m:ℝ)*T m ≤ 1024*(2:ℝ)^depth m := by
  rw [depth,pow_add]
  constructor <;> linarith only [w.first,w.second]

theorem geometry : Geometry (count m) (depth m) (split m) := by
  have ht := w.t_pos
  have tail : (depth m:ℝ)^2 ≤ (block m:ℝ) := by
    have h : (4:ℝ) ≤ 2*T m ^ 2 := by nlinarith [w.large]
    linarith only [w.block_range.1,mul_le_mul_of_nonneg_right h (sq_nonneg (T m)),
      pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (depth m))
        (show (depth m:ℝ) ≤ 2 * T m by linarith [w.depth_low]) 2]
  have small : (block m:ℝ) * ((depth m:ℝ)+1)^2 ≤ (2:ℝ)^depth m := by
    have h := mul_le_mul w.block_range.2 (pow_le_pow_left₀ (by positivity) w.depth_low 2)
      (by positivity) (by positivity)
    linarith only [h,w.depth_power.2,w.slack,
      pow_le_pow_right₀ w.t_one (show 6 ≤ 9 by decide),pow_nonneg ht.le 6,
      mul_le_mul_of_nonneg_left w.t_one (Nat.cast_nonneg (α:=ℝ) m)]
  have large : 512*(2:ℝ)^depth m ≤ (width m:ℝ) * (depth m:ℝ)^2 :=
    w.depth_power.1.trans w.width_large
  refine ⟨w.count_pos,?_,?_,?_,?_⟩
  · rw [split,depth]
    have h := w.depth
    omega
  · unfold block at small
    exact_mod_cast small
  · unfold width block at large
    exact_mod_cast large
  · unfold block at tail
    exact_mod_cast tail

theorem poly_cost : 1000 * (depth m:ℝ)^2 * block m ≤ spare m / 2 := by
  have ht := w.t_pos
  have h := mul_le_mul
    (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (depth m))
      (show (depth m:ℝ) ≤ 2*T m by linarith [w.depth_low]) 2)
    w.block_range.2 (by positivity) (by positivity)
  rw [spare,le_div_iff₀ two_pos,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h (pow_nonneg ht.le 3),w.slack,pow_nonneg ht.le 9]

theorem loose_cost :
    (depth m:ℝ)*count m + top (depth m) (split m) ≤ spare m / 2 := by
  have ht := w.t_pos
  have h₁ : (depth m:ℝ)*count m*block m ≤ m := by
    have h := w.width_small
    rw [width,Nat.cast_mul] at h
    linarith only [h,show 0 ≤ (count m:ℝ)*block m by positivity]
  have h₂ : 64*(top (depth m) (split m):ℝ)*block m ≤ m * T m := by
    rw [mul_assoc,← Nat.cast_mul,block,w.geometry.top_mul]
    push_cast
    linarith only [w.depth_power.1]
  have h₃ : 64*(1+T m/64) ≤ 2*T m := by linarith [w.large]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) m)
  rw [spare,le_div_iff₀ two_pos,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ ht).mp
  have h₅ := mul_le_mul_of_nonneg_left w.block_range.1
    (show 0 ≤ (depth m:ℝ) * count m + top (depth m) (split m) by positivity)
  linarith only [h₁,h₂,h₄,h₅]

theorem budget : capCost (count m) (depth m) (split m) ≤ m := by
  rw [capCost,←spent_cost]
  have h : (spent m:ℝ) + depth m * (count m:ℝ) + top (depth m) (split m) +
      1000 * (depth m:ℝ)^2 * block m ≤ m := by
    linarith only [w.poly_cost,w.loose_cost,w.spent_bounds.2]
  unfold block at h
  exact_mod_cast h

theorem through : BudgetAsymptotics.Circuit.Through m w.geometry.target := by
  apply w.geometry.exact (b:=bits m) _ _ (bits_bound w.positive) w.budget
  · rw [depth]; omega
  · rw [depth]; have h := w.budget_bits; omega

theorem square_loss : (m:ℝ)^2 - (spent m:ℝ)^2 ≤ (m:ℝ)^2/(8*T m^3) := by
  have ht := w.t_pos
  calc
    _ = ((m:ℝ)-spent m) * ((m:ℝ)+spent m) := by ring
    _ ≤ 2*spare m * (2*m) :=
      mul_le_mul (by linarith only [w.spent_bounds.1]) (by linarith only [w.spent_range.2])
        (by positivity) (by exact mul_nonneg two_pos.le w.spare_pos.le)
    _ = _ := by rw [spare]; ring

/-- One extra layer in the leading denominator is enough to pay for
rounding and all degree loss from the initial block. -/
theorem depth_loss :
    (m:ℝ)^2/(8*T m^3) + (m:ℝ)*width m + (width m:ℝ)^2 ≤ (m:ℝ)^2/depth m := by
  have ht := w.t_pos
  have hs : 0 < (depth m:ℝ) := by linarith [w.depth_high]
  have hd := w.depth_low
  have ha : (width m:ℝ) ≤ m / ((depth m:ℝ)+1) := (le_div_iff₀ (by positivity)).mpr
    (by rw [mul_comm];exact w.width_small)
  have hc : (depth m:ℝ) * ((depth m:ℝ)+1)^2 ≤ 8*T m^3 := by
    have h := mul_le_mul (show (depth m:ℝ) ≤ 2*T m by linarith only [hd])
      (pow_le_pow_left₀ (by positivity) hd 2) (by positivity) (by positivity)
    linarith only [h]
  calc
    _ ≤ (m:ℝ)^2 / (depth m * ((depth m:ℝ)+1)^2) + (m:ℝ)*(m / ((depth m:ℝ)+1)) +
        (m / ((depth m:ℝ)+1))^2 :=
      add_le_add (add_le_add
        (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hc)
        (mul_le_mul_of_nonneg_left ha (by positivity))) (pow_le_pow_left₀ (by positivity) ha 2)
    _ = _ := by field_simp; ring

theorem target_bound : (m:ℝ)^2 - (m:ℝ)^2 / depth m ≤ w.geometry.target := by
  have h := w.geometry.target_bounds.1
  rw [←spent_cost] at h
  have h₁ : (spent m:ℝ)^2 ≤ (w.geometry.target:ℝ) + spent m * (width m:ℝ) +
      (width m:ℝ)^2 := by
    unfold width block
    exact_mod_cast h
  have h₂ := mul_le_mul_of_nonneg_right w.spent_range.2 (Nat.cast_nonneg (α:=ℝ) (width m))
  linarith only [h₁,h₂,w.square_loss,w.depth_loss]

theorem deficit : (m:ℝ)^2 - d m ≤ (m:ℝ)^2 / depth m := by
  have hd : w.geometry.target ≤ d m := by
    rw [d_eq_XuWang]
    exact w.through.le_boundary.1
  linarith only [w.target_bound,show (w.geometry.target:ℝ) ≤ d m by exact_mod_cast hd]

theorem deficit_smooth : (m:ℝ)^2 - d m ≤ (m:ℝ)^2 / (T m + V m - 10) := by
  apply w.deficit.trans
  apply div_le_div_of_nonneg_left (sq_nonneg _)
  · linarith [w.large,w.offset]
  · rw [depth];push_cast;linarith only [w.floor]

end Wide

/-- Exact evaluation through the improved integer cap. -/
theorem floor_construction :
    ∀ᶠ m : ℕ in atTop, ∃ r : ℕ,
      (m:ℝ)^2 - (m:ℝ)^2 /
        ((⌊Real.logb 2 m + Real.logb 2 (Real.logb 2 m)⌋₊ - 9 : ℕ) : ℝ) ≤ r ∧
      r ≤ d m ∧ ∀ p : ℝ[X], p.natDegree ≤ r → Can m p := by
  filter_upwards [wide_eventually] with m w
  refine ⟨w.geometry.target,?_,?_,?_⟩
  · have h := w.target_bound
    conv_lhs at h => rw [w.depth_eq]
    exact h
  · rw [d_eq_XuWang]
    exact w.through.le_boundary.1
  · intro p hp
    obtain ⟨n,hn,prog⟩ := w.through p hp
    exact Transfer.can_iff.mpr ⟨n,hn,prog.computes⟩

/-- The corresponding bound without floors. -/
theorem refined_deficit :
    ∀ᶠ m : ℕ in atTop, (m:ℝ)^2 - d m ≤
      (m:ℝ)^2 / (Real.logb 2 m + Real.logb 2 (Real.logb 2 m) - 10) := by
  filter_upwards [wide_eventually] with m w using w.deficit_smooth

/-- Coefficient in the normalisation of the tapered construction. -/
theorem deficit_le_leading_add_ten :
    ∀ᶠ m : ℕ in atTop, (m:ℝ)^2 - d m ≤ leading m + 10 * scale m := by
  filter_upwards [wide_eventually] with m w
  have ht := w.t_pos
  have hv : T m ≤ T m + V m - 10 := by linarith [w.offset]
  have hz := ht.trans_le hv
  have ha : T m ≤ T m + V m := by linarith [w.offset]
  have hb := ht.trans_le ha
  apply w.deficit_smooth.trans
  unfold leading scale
  rw [←sub_le_iff_le_add']
  calc
    _ = 10 * ((m:ℝ)^2 / ((T m + V m - 10)*(T m + V m))) := by field_simp;ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      rw [sq]
      exact mul_le_mul hv ha ht.le hz.le

#print axioms MF25.Retune.floor_construction
#print axioms MF25.Retune.refined_deficit
#print axioms MF25.Retune.deficit_le_leading_add_ten

end MF25.Retune

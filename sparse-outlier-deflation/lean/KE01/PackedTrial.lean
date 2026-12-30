import KE01.PackedSolve
import KE01.EarlyFilter

/-! # A single filter on the rounded input, without a sampling chain -/
noncomputable section
open Matrix Finset
open scoped Classical
namespace KE01.TracePower.Packing
open Power Stack Switch Recursive
abbrev Params := Early.Params
variable {n : ℕ} (p : Params n)

def s := scale n p.l
def shift := 64 * p.κ^2 * s p
def ApproxInput (C : Mat n) :=
  ∀ i j, |C i j - p.A i j| ≤ ((2:ℝ)^(p.l+2))⁻¹

theorem scale_pos : 0 < s p := Power.scale_pos p.positive p.l
theorem lower : 64*s p ≤ shift p :=
  mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num)
    (one_le_pow₀ p.d.bound)) (scale_pos p).le
theorem shift_pos : 0 < shift p :=
  lt_of_lt_of_le (mul_pos (by norm_num) (scale_pos p)) (lower p)

theorem input_err {C : Mat n} (hc : ApproxInput p C) (x : Vec n) :
    len2 ((C - p.A) *ᵥ x) ≤ s p * len2 x := by
  let z := ((2:ℝ)^(p.l+2))⁻¹
  have hrow (i : Fin n) : ∑ j, ((C-p.A) i j)^2 ≤ (n:ℝ)*z^2 := by
    refine le_trans (b:=∑ _ : Fin n, z^2) (sum_le_sum (s:=univ) fun j _ => ?_) ?_
    · exact (sq_abs _).ge.trans (pow_le_pow_left₀ (abs_nonneg _) (hc i j) 2)
    · rw [sum_const,card_fin,nsmul_eq_mul]
  rw [len2_sum]
  calc
    _ ≤ ∑ _ : Fin n, (n:ℝ)*z^2*len2 x := by
      refine sum_le_sum fun i _ => ?_
      rw [len2_sum]
      exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
        (mul_le_mul_of_nonneg_right (hrow i) (sum_nonneg (fun _ _ => sq_nonneg _)))
    _ = (n:ℝ)*((n:ℝ)*z^2*len2 x) := by rw [sum_const,card_fin,nsmul_eq_mul]
    _ ≤ _ := by
      rw [← mul_assoc,← mul_assoc,←sq]
      apply mul_le_mul_of_nonneg_right _ (len2_nonneg _)
      unfold z s scale
      rw [inv_pow,←div_eq_mul_inv,←pow_mul,show (4:ℝ)=2^2 by norm_num,← pow_mul]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))

theorem perturb {C : Mat n} (hc : ApproxInput p C) : Approx p.A C (shift p) := by
  intro x
  let y := p.A *ᵥ x
  let z := C *ᵥ x
  have hh : len2 (z-y) ≤ s p *len2 x := by simpa [z,y,sub_mulVec] using input_err p hc x
  have hu := mul_le_mul_of_nonneg_right (lower p) (len2_nonneg x)
  have h1 := len2_nonneg (y - (2:ℝ) • z)
  have h2 := len2_nonneg ((3:ℝ) • y - (2:ℝ) • z)
  have h3 := mul_nonneg (scale_pos p).le (len2_nonneg x)
  change (len2 y + shift p * len2 x) / 2 ≤ len2 z + shift p*len2 x ∧
    len2 z + shift p*len2 x ≤ 3/2*(len2 y+shift p*len2 x)
  simp only [len2,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm z y] at *
  constructor <;> linarith only [hh,hu,h1,h2,h3]

def F (C : Mat n) (w : FastEmbed.Ω n) :=
  PowerCore.filter C (FastEmbed.R n p.k p.L w)ᵀ (shift p) p.L
def P (C : Mat n) (w : FastEmbed.Ω n) :=
  PowerCore.preconditioner C (F p C w) (shift p)

def Good (C : Mat n) (w : FastEmbed.Ω n) :=
  ∀ x, x ⬝ᵥ (P p C w *ᵥ x) ≤ Stack.ridge C (shift p) x ∧
    Stack.ridge C (shift p) x ≤ 113*(x ⬝ᵥ (P p C w *ᵥ x))

theorem good_draw {C : Mat n} (hc : ApproxInput p C) :
    ∃ bad : Finset (FastEmbed.Ω n),
    (∑ z ∈ bad, (FastEmbed.law n p.k p.L).mass z) ≤ allowance p.L ∧
      ∀ w ∉ bad, Good p C w := by
  have hs : sv p.A p.k ^ 2 ≤ shift p := by
    have h := (trial_bounds p.d.hkn p.d.unit p.d.norm p.d.tail p.reached).2.1
    refine h.trans ?_
    change 16*p.κ^2*s p ≤ 64*p.κ^2*s p
    have := scale_pos p
    gcongr
    norm_num
  have hcol : Approx Cᵀ Cᵀ (shift p) := by
    intro x
    have h0 : 0 ≤ Stack.ridge Cᵀ (shift p) x := add_nonneg (len2_nonneg _)
      (mul_nonneg (shift_pos p).le (len2_nonneg _))
    constructor <;> linarith
  obtain ⟨t,Q,htk,htm,hQ,hcom,hlow⟩ :=
    PowerCore.frame (shift_pos p) hs (perturb p hc) hcol
  obtain ⟨bad,hbad,hemb⟩ := FastEmbed.lower Q hQ htk htm p.dim p.hL
  refine ⟨bad,hbad,?_⟩
  intro w hw
  refine (PowerCore.terminal (R:=(FastEmbed.R n p.k p.L w)ᵀ) (shift_pos p)
    p.hl hQ hcom hlow ?_ ?_).2
  · simpa only [transpose_transpose] using hemb w hw
  · intro y
    rw [transpose_transpose]
    exact (FastEmbed.upper p.dim w y).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega)) (len2_nonneg y))

theorem hk : p.κ ≤ 2^p.L :=
  p.small.trans (by exact_mod_cast (p.d.hkn.le.trans p.dim))

theorem size {v : ℝ} (hv : v ≤ s p) (x : Vec n) :
    Doubling.en (primal p.A v) x ≤ 2^(3*p.L)*len2 x := by
  rw [Doubling.en,primal_form,Stack.ridge]
  have h : (n:ℝ) ≤ 2^p.L := by exact_mod_cast p.dim
  have h₁ : sv p.A 0^2 ≤ (2:ℝ)^(p.L*2) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (sv_nn _ _) ((normalized_bounds p.d.norm).2.trans h) 2
  have h₂ : v ≤ 2^(p.L*2) := by
    rw [pow_mul]
    exact hv.trans ((div_le_self (by positivity : 0 ≤ (n:ℝ)^2)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))).trans
        (pow_le_pow_left₀ (by positivity) h 2))
  refine (add_le_add (max_bound p.A x) le_rfl).trans ?_
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ (len2_nonneg _)
  refine (add_le_add h₁ h₂).trans ?_
  rw [← two_mul, ← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) (by have := p.hl; omega)


variable {C : Mat n} {w : FastEmbed.Ω n} {v : ℝ}

theorem precondition (hc : ApproxInput p C) (hw : Good p C w) (hv : v ≤ s p)
    (hv0 : 0 ≤ v) (hg : (primal p.A v).PosDef)
    (hf : ∀ x, s p * len2 x ≤ Stack.ridge p.A v x) :
    Refine.Interval (primal p.A v) (P p C w)⁻¹ (Doubling.lo p.κ) 256 := by
  have hp : (P p C w).PosDef := PowerCore.preconditioner_pos _ _ (shift_pos p)
  have hκ : 1 ≤ p.κ^2 := one_le_pow₀ p.d.bound
  have ha : 0 < 256*p.κ^2 := by linarith
  have h1 (x : Vec n) :
      x ⬝ᵥ (P p C w *ᵥ x) ≤ 256*p.κ^2*(x ⬝ᵥ (primal p.A v *ᵥ x)) := by
    rw [primal_form]
    have h2 := (hw x).1.trans (perturb p hc x).2
    have h3 := mul_le_mul_of_nonneg_left (hf x) (sq_nonneg p.κ)
    have h4 := mul_le_mul_of_nonneg_right hκ (len2_nonneg (p.A *ᵥ x))
    have h5 := mul_nonneg (sq_nonneg p.κ) (mul_nonneg hv0 (len2_nonneg x))
    unfold Stack.ridge at h2 h3 ⊢
    unfold shift at h2
    linarith only [h2,h3,h4,h5,len2_nonneg (p.A *ᵥ x)]
  have h2 (x : Vec n) :
      x ⬝ᵥ (primal p.A v *ᵥ x) ≤ 256*(x ⬝ᵥ (P p C w *ᵥ x)) := by
    rw [primal_form]
    have h3 := (perturb p hc x).1.trans (hw x).2
    have h4 := mul_le_mul_of_nonneg_right (hv.trans (show s p ≤ shift p by
      linarith only [lower p,scale_pos p])) (len2_nonneg x)
    have h0 := Doubling.en_nn hp x
    unfold Doubling.en at h0
    unfold Stack.ridge at h3 ⊢
    linarith only [h3,h4,h0]
  intro x
  refine ⟨?_,Refine.order_inverse hg hp (by norm_num) h2 x⟩
  rw [Doubling.lo,div_mul_eq_mul_div,one_mul,div_le_iff₀ ha,mul_comm]
  exact Refine.order_inverse hp hg ha h1 x

def Goal (q : Vec n → Work (Vec n)) : Prop :=
  (∀ v, len2 (s p • (Doubling.apply p.A q (s p) p.κ p.L v).val -
    s p • ((primal p.A (s p))⁻¹ *ᵥ v)) ≤ (1/2^(200*p.L))^2*len2 v) ∧
  (s p ≤ sv p.A (n-1)^2 → p.d.Correct
    (Doubling.apply p.A q 0 p.κ p.L (p.Aᵀ *ᵥ p.d.b)).val)

theorem solve_draw (hc : ApproxInput p C) (hw : Good p C w)
    {q : Vec n → Work (Vec n)} (hq : Doubling.precise p.L (P p C w)⁻¹ q) :
    Goal p q := by
  have hp : (P p C w).PosDef := PowerCore.preconditioner_pos _ _ (shift_pos p)
  have hs := scale_pos p
  constructor
  · have hv : ∀ x, s p * len2 x ≤ Stack.ridge p.A (s p) x := fun _ =>
      le_add_of_nonneg_left (len2_nonneg _)
    exact Doubling.shifted hs hp.inv (precondition p hc hw le_rfl hs.le (primal_pos _ hs) hv)
      p.d.bound p.hL (hk p) (size p le_rfl) hq
  intro he
  have hg : (primal p.A 0).PosDef := by
    simpa [Switch.primal] using PosDef.conjTranspose_mul_self p.A
      (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det p.A).mpr p.d.unit))
  have hf (x) : s p*len2 x ≤ Stack.ridge p.A 0 x := by
    rw [Stack.ridge,zero_mul,add_zero]
    exact (mul_le_mul_of_nonneg_right he (len2_nonneg x)).trans (min_bound _ _)
  exact Doubling.physical p.d.unit hp.inv (precondition p hc hw hs.le le_rfl hg hf)
    p.d.bound p.hL (hk p) (size p hs.le) hq
    (budget_spec p.positive p.l p.d.lo p.d.hi).2.2.1 p.d.b

#print axioms good_draw
#print axioms solve_draw
end KE01.TracePower.Packing

namespace KE01.TracePower.Packing
variable {n : ℕ} (p : Params n)

theorem trial_index : p.l ≤ p.L := by
  unfold Early.Params.L Power.budget
  omega

theorem reciprocal : (shift p)⁻¹ ≤ 2^(2*p.L) := by
  have hl : s p ≤ shift p := by linarith only [scale_pos p, lower p]
  rw [← one_div]
  refine (one_div_le_one_div_of_le (scale_pos p) hl).trans ?_
  rw [one_div, s, Power.scale, inv_div]
  refine (div_le_self (by positivity) (one_le_pow₀ (by exact_mod_cast p.positive))).trans ?_
  rw [pow_mul,show (2:ℝ)^2 = 4 by norm_num]
  exact pow_le_pow_right₀ (by norm_num) (trial_index p)
end KE01.TracePower.Packing

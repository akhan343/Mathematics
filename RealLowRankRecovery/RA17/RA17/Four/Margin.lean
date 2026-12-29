module

public import RA17.Four
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sharp normalized squared-minor margin for the single fixed size-four pencil.
All minors here use increasing row and column triples. -/

@[expose] public section
noncomputable section
namespace RA17.Four.Margin

def a : ℝ := (Real.sqrt 105-9)/12
def optimum : ℝ := 82-70*Real.sqrt 105/9
def tangent (u : ℝ) : ℝ := 4-144*u^2-128*u^3

theorem coefficients : 0 < a ∧ a < 1 ∧ 6*a^2+9*a-1=0 ∧ tangent a = optimum := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 105)
  have hl := Real.sqrt_nonneg 105
  have hr : 6*a^2+9*a-1=0 := by unfold a; nlinarith
  have he : tangent a = 12-280*a/3 := by
    unfold tangent
    linarith [congrArg (fun x : ℝ => a*x) hr]
  refine ⟨?_,?_,hr,?_⟩
  · unfold a; nlinarith
  · unfold a; nlinarith
  · rw [he]; unfold a optimum; ring

theorem reduced (x y z s t u : ℝ) :
    let p := x^2+y^2+z^2
    let q := s^2+t^2
    let n := p+q
    energy (matrix x y z s t) - tangent u*n^3 =
      ((144+128*u)*n+64*q)*(q-u*n)^2 +
        32*(6*u^2+9*u-1)*q*n^2 + 64*z^2*q*n := by
  have h := sos x y z s t
  dsimp only [tangent] at h ⊢
  linarith only [h]

theorem lower {u : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ 6*u^2+9*u-1) (v : Params) :
    tangent u * (∑ i, v i^2)^3 ≤ energy (pencil v) := by
  have hn : (∑ i, v i^2) = v 0^2+v 1^2+v 2^2+(v 3^2+v 4^2) := by
    simp [Fin.sum_univ_succ]; ring
  rw [hn, ← sub_nonneg]
  change 0 ≤ energy (matrix (v 0) (v 1) (v 2) (v 3) (v 4)) - _
  rw [reduced]
  positivity

theorem sharp (v : Params) : optimum * (∑ i, v i^2)^3 ≤ energy (pencil v) := by
  obtain ⟨h,_,hr,he⟩ := coefficients
  rw [← he]
  exact lower h.le hr.ge v

theorem attained : ∃ v : Params, (∑ i, v i^2) = 1 ∧ energy (pencil v) = optimum := by
  obtain ⟨h,h',hr,he⟩ := coefficients
  let x := Real.sqrt (1-a)
  let s := Real.sqrt a
  have hx : x^2 = 1-a := Real.sq_sqrt (by linarith)
  have hs : s^2 = a := Real.sq_sqrt h.le
  refine ⟨![x,0,0,s,0], ?_, ?_⟩
  · simp [Fin.sum_univ_succ,hx,hs]
  · change energy (matrix x 0 0 s 0) = optimum
    have ht := reduced x 0 0 s 0 a
    simp [hx,hs,hr,he] at ht
    linarith

theorem criterion (e : ℝ) :
    (∀ v : Params, e * (∑ i, v i^2)^3 ≤ energy (pencil v)) ↔ e ≤ optimum := by
  constructor
  · intro h
    obtain ⟨v,hv,he⟩ := attained
    simpa [hv,he] using h v
  · intro h v
    exact (mul_le_mul_of_nonneg_right h (by positivity)).trans (sharp v)

/-- The dyadic search returned this rational lower margin. -/
def eps : ℝ :=
  8942081764156827878832314785998526346793782588781411439652349366906336963856764858729 /
  3885337784451458141838923813647037813284813678104279042503624819477808570410416996352

theorem rational : 2 < eps ∧ eps ≤ optimum ∧ optimum - eps < 1/10^27 := by
  let u : ℝ := 8232801494394454652395804103/79228162514264337593543950336
  have he : eps = tangent u := by unfold eps tangent u; norm_num
  refine ⟨by unfold eps; norm_num, ?_, ?_⟩
  · rw [he, ← criterion]
    exact lower (by unfold u; norm_num) (by unfold u; norm_num)
  · have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 105)
    have hn := Real.sqrt_nonneg 105
    let b := (82-eps-1/10^27)*9/70
    have hb : b^2 < 105 := by unfold b eps; norm_num
    have ht : b < Real.sqrt 105 := by nlinarith
    unfold b at ht
    unfold optimum
    linarith only [ht]

#print axioms rational
#print axioms coefficients
#print axioms reduced
#print axioms lower
#print axioms sharp
#print axioms attained
#print axioms criterion
end RA17.Four.Margin

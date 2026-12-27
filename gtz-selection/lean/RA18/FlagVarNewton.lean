module
public import RA18.FlagVarDiscrepancy
public import RA18.Nuclear
@[expose] public section

/-! Newton's identities for the first four sums of Gram minors. -/
noncomputable section
open Matrix Finset Polynomial
namespace RA18.Volume.FlagVar

structure Newton (q : ℝ[X]) (p : ℕ → ℝ) : Prop where
  zero : q.coeff 0 = 1
  one : q.coeff 1 = p 1
  two : 2 * q.coeff 2 = p 1 ^ 2 - p 2
  three : 6 * q.coeff 3 = p 1 ^ 3 - 3*p 1*p 2 + 2*p 3
  four : 24 * q.coeff 4 =
    p 1 ^ 4 - 6*p 1^2*p 2 + 3*p 2^2 + 8*p 1*p 3 - 6*p 4

theorem Newton.step {q : ℝ[X]} {p : ℕ → ℝ} (h : Newton q p) (u : ℝ) :
    Newton ((1+X*C u)*q) (fun j => u^j + p j) := by
  constructor <;> simp only [add_mul,one_mul,mul_assoc,coeff_add,coeff_X_mul,
    coeff_X_mul_zero,coeff_C_mul,add_zero,h.zero]
  · linear_combination h.one
  · linear_combination h.two + 2*u*h.one
  · linear_combination h.three + 3*u*h.two
  · linear_combination h.four + 4*u*h.three

theorem newton_prod {α : Type} (s : Finset α) (f : α → ℝ) :
    Newton (∏ i ∈ s, (1+X*C (f i))) (fun j => ∑ i ∈ s, f i ^ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => constructor <;> norm_num [Polynomial.coeff_one]
  | @insert i s hi ih =>
    simp only [prod_insert hi,sum_insert hi]
    exact ih.step (f i)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

def ej (A : Frame ι r) (j : ℕ) :=
  ∑ S ∈ powersetCard j univ, (rowGram A S).det

def pol (D : Matrix (Fin r) (Fin r) ℝ) : ℝ[X] :=
  (1 + (X:ℝ[X]) • D.map C).det

theorem coefficient (A : Frame ι r) (j : ℕ) :
    (pol (realGram A univ)).coeff j = ej A j := by
  simpa only [realGram,pol,ej,one_smul,prod_const_one,one_mul] using
    minors_gram_sum A (fun _ => 1) univ j

theorem newton (D : Matrix (Fin r) (Fin r) ℝ) (hd : D.PosSemidef) :
    Newton (pol D) (fun j => (D^j).trace) := by
  let f := hd.isHermitian.eigenvalues
  have he : pol D = ∏ i, (1+X*C (f i)) := by
    apply Polynomial.funext
    intro t
    have hv : (pol D).eval t = (1+t • D).det := by
      rw [pol,← coe_evalRingHom,RingHom.map_det]
      apply congrArg Matrix.det
      ext i j : 1
      simp [Matrix.one_apply,apply_ite]; ring
    rw [hv,RA18.Radial.det_formula D hd,← coe_evalRingHom,map_prod]
    simp [f]; exact Finset.prod_congr rfl fun i _ => by ring
  have hp : (fun j : ℕ => (D^j).trace) = fun j => ∑ i, f i ^ j := by
    funext j
    conv_lhs =>
      rw [hd.isHermitian.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
        trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, diagonal_pow,trace_diagonal]
    simp [f]
  rw [he,hp]
  exact newton_prod _ _

theorem moments (A : Frame ι r) :
    let D := realGram A univ
    D.trace = ej A 1 ∧
    (D^2).trace = (ej A 1)^2 - 2*ej A 2 ∧
    (D^2).trace^2 - (D^4).trace =
      2 * (ej A 2)^2 - 4 * ej A 1 * ej A 3 + 4 * ej A 4 := by
  have h := newton _ (gram_psd A univ)
  have h1 := h.one
  have h2 := h.two
  have h3 := h.three
  have h4 := h.four
  simp only [coefficient,pow_one] at h1 h2 h3 h4
  dsimp only
  refine ⟨h1.symm,by rw [h1]; linarith only [h2],?_⟩
  rw [h1]
  let D := realGram A univ
  linear_combination -h4/6 + 2*D.trace*h3/3 -
    (2*ej A 2 + D.trace^2 - (D^2).trace)*h2/2

#print axioms moments
end RA18.Volume.FlagVar

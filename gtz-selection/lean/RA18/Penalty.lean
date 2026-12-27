module
public import RA18.PenaltyDefs
@[expose] public section
/-! A sequence of unconstrained stationary points converging in objective
value to a compact constrained maximum. The perturbation need not be
coercive, since maximization starts on a fixed box. -/
noncomputable section
open MvPolynomial Filter Topology
namespace RA18.Penalty
variable {ι : Type}

private lemma continuous_val (p : MvPolynomial ι ℤ) : Continuous (val p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    change Continuous (fun x => val (C a) x)
    simpa only [val,eval₂_C] using
      (continuous_const : Continuous fun _ : ι → ℝ => (Int.castRingHom ℝ) a)
  | add p q hp hq =>
    change Continuous (fun x => val (p+q) x)
    simpa only [val,eval₂_add] using! hp.add hq
  | mul_X p i hp =>
    change Continuous (fun x => val (p * X i) x)
    simpa only [val,eval₂_mul,eval₂_X] using! hp.mul (continuous_apply i)

private lemma partial_val [DecidableEq ι] (p : MvPolynomial ι ℤ) (x : ι → ℝ) (i : ι) :
    HasDerivAt (fun r => val p (Function.update x i r)) (val (pderiv i p) x) (x i) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [val,pderiv_C,eval₂_zero,eval₂_C]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    simpa only [val,map_add,eval₂_add] using! hp.add hq
  | mul_X p j hp =>
    by_cases e : j = i
    · subst j
      simpa only [val,pderiv_mul,pderiv_X_self,eval₂_add,eval₂_mul,eval₂_X,
        eval₂_one,Function.update_self,Function.update_eq_self,mul_one] using! hp.mul (hasDerivAt_id' (x i))
    simpa only [val,pderiv_mul,pderiv_X_of_ne e,eval₂_add,eval₂_mul,eval₂_X,
      eval₂_zero,Function.update_of_ne e,mul_zero,add_zero] using! hp.mul_const (x j)

variable [Fintype ι]
private def barrier (d : ℕ) (x : ι → ℝ) := (∑ i, x i ^ (d+1))/((d:ℝ)+1)

private lemma continuous_barrier (d : ℕ) : Continuous (barrier (ι := ι) d) := by
  unfold barrier
  fun_prop

variable [DecidableEq ι]
private lemma partial_barrier (d : ℕ) (x : ι → ℝ) (i : ι) :
    HasDerivAt (fun r => barrier d (Function.update x i r)) (x i ^ d) (x i) := by
  let C := ∑ j ∈ Finset.univ.erase i, x j ^ (d+1)
  have h : (fun r => barrier d (Function.update x i r)) =
      fun r => (r^(d+1)+C)/((d:ℝ)+1) := by
    funext r
    unfold barrier
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),Function.update_self]
    congr 2
    exact Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [h]
  have eq : (x i)^d = (((d:ℝ)+1)*(x i)^d)/((d:ℝ)+1) := by field_simp
  rw [eq]
  simpa using (((hasDerivAt_id' (x i)).pow (d+1)).add_const C).div_const ((d:ℝ)+1)

private def objective (g p : MvPolynomial ι ℤ) (d : ℕ) (t : ℝ) (x : ι → ℝ) :=
  t * (val g x - t * barrier d x) - val p x

private def cube (R : ℝ) := {x : ι → ℝ | ∀ i, |x i| ≤ R}

private lemma critical (g p : MvPolynomial ι ℤ) (d : ℕ) (t R : ℝ) (x : ι → ℝ)
    (hx : ∀ i, |x i| < R) (hm : IsMaxOn (objective g p d t) (cube R) x) (i : ι) :
    t ^ 2 * x i ^ d = t * val (pderiv i g) x - val (pderiv i p) x := by
  have h : IsLocalMax (fun r => objective g p d t (Function.update x i r)) (x i) := by
    have hn : ∀ᶠ r : ℝ in 𝓝 (x i), |r| < R :=
      (continuousAt_id.abs.eventually (gt_mem_nhds (hx i)))
    filter_upwards [hn] with r hr
    rw [Function.update_eq_self]
    apply hm
    intro j
    by_cases h : j = i
    · subst j
      simpa using hr.le
    simpa [Function.update_of_ne h] using (hx j).le
  have hd := ((partial_val g x i).sub ((partial_barrier d x i).const_mul t)).const_mul t
  have hs := h.hasDerivAt_eq_zero (hd.sub (partial_val p x i))
  linarith only [hs]

omit [Fintype ι] [DecidableEq ι] in
private lemma compact_cube (R : ℝ) : IsCompact (cube (ι := ι) R) := by
  have e : cube (ι := ι) R = Set.univ.pi (fun _ => Set.Icc (-R) R) := by
    ext y
    simp only [cube,Set.mem_ofPred_eq,Set.mem_pi,Set.mem_univ,true_implies,Set.mem_Icc,abs_le]
  rw [e]
  exact isCompact_univ_pi fun _ => isCompact_Icc

omit [DecidableEq ι] in
private lemma optima (g p : MvPolynomial ι ℤ) (d : ℕ) (R : ℝ)
    (x₀ : ι → ℝ) (hx : x₀ ∈ cube R) (t : ℝ) :
    ∃ x ∈ cube R, IsMaxOn (objective g p d t) (cube R) x := by
  apply (compact_cube R).exists_isMaxOn ⟨x₀,hx⟩
  have hc : Continuous (objective g p d t) :=
    (continuous_const.mul ((continuous_val g).sub
      (continuous_const.mul (continuous_barrier d)))).sub (continuous_val p)
  exact hc.continuousOn

omit [DecidableEq ι] in
private lemma limit (g p : MvPolynomial ι ℤ) (d : ℕ) (v R : ℝ)
    (x₀ : ι → ℝ) (hx : x₀ ∈ cube R) (hp₀ : val p x₀ = 0) (hg₀ : val g x₀ = v)
    (hp : ∀ y, 0 ≤ val p y)
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (ht' : Tendsto t atTop (𝓝 0))
    (z : ℕ → ι → ℝ) (hm : ∀ n, IsMaxOn (objective g p d (t n)) (cube R) (z n))
    (x : ι → ℝ) (hz : Tendsto z atTop (𝓝 x)) :
    val p x = 0 ∧ v ≤ val g x := by
  have ht₁ : Tendsto (fun n => v - t n * barrier d x₀) atTop (𝓝 v) := by
    simpa using (tendsto_const_nhds (x := v) (f := atTop)).sub (ht'.mul_const (barrier d x₀))
  have ht₂ : Tendsto (fun n => val g (z n) - t n * barrier d (z n)) atTop (𝓝 (val g x)) := by
    simpa only [zero_mul,sub_zero,Function.comp_apply] using!
      (((continuous_val g).tendsto _).comp hz).sub
        (ht'.mul (((continuous_barrier d).tendsto _).comp hz))
  have ht₃ : Tendsto (fun n => val p (z n)) atTop (𝓝 (val p x)) :=
    ((continuous_val p).tendsto _).comp hz
  have ha (n : ℕ) : t n * (v - t n * barrier d x₀) ≤
      t n * (val g (z n) - t n * barrier d (z n)) - val p (z n) := by
    simpa only [Set.mem_ofPred_eq,objective,hg₀,hp₀,sub_zero] using hm n hx
  have h₁ := le_of_tendsto_of_tendsto' (ht'.mul ht₁) ((ht'.mul ht₂).sub ht₃) ha
  refine ⟨le_antisymm (by linarith only [h₁]) (hp x),?_⟩
  apply le_of_tendsto_of_tendsto' ht₁ ht₂
  intro n
  exact le_of_mul_le_mul_left ((ha n).trans (sub_le_self _ (hp (z n)))) (ht n)

/-- Maximize a small polynomial perturbation on the compact box and take
a convergent subsequence. Every zero of the penalty is interior, so the
stationarity equations eventually hold without boundary terms. -/
theorem station (g p : MvPolynomial ι ℤ) (v : ℝ) (h : Attains g p v)
    (d : ℕ) (_hd : 0 < d) : Station g p v d := by
  -- The compact-box argument also works when d is zero.
  obtain ⟨R,_,hp,hz,x₀,hp₀,hg₀⟩ := h
  have hx₀ : x₀ ∈ cube R := fun i => ((hz x₀ hp₀).1 i).le
  let t : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have ht (n : ℕ) : 0 < t n := by unfold t; positivity
  have ht' : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose z hz₀ hm using fun n => optima g p d R x₀ hx₀ (t n)
  obtain ⟨x,_,φ,hφ,hx⟩ := (compact_cube R).tendsto_subseq hz₀
  obtain ⟨hx₁,hx₂⟩ := limit g p d v R x₀ hx₀ hp₀ hg₀ hp
    (t ∘ φ) (fun n => ht (φ n)) (ht'.comp hφ.tendsto_atTop)
    (z ∘ φ) (fun n => hm (φ n)) x hx
  have hx₃ : val g x = v := le_antisymm (hz x hx₁).2 hx₂
  have hi : ∀ᶠ n in atTop, ∀ i, |z (φ n) i| < R := by
    rw [Filter.eventually_all]
    intro i
    exact ((tendsto_pi_nhds.mp hx i).abs).eventually (gt_mem_nhds ((hz x hx₁).1 i))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hi
  refine ⟨fun n => t (φ (n+N)),fun n => z (φ (n+N)),fun n => (ht _).ne',
    (ht'.comp hφ.tendsto_atTop).comp (tendsto_add_atTop_nat N),?_,?_⟩
  · rw [←hx₃]
    exact (((continuous_val g).tendsto _).comp hx).comp (tendsto_add_atTop_nat N)
  intro n i
  exact critical g p d _ R _ (hN _ (Nat.le_add_left _ _)) (hm (φ (n+N))) i

#print axioms station
end RA18.Penalty

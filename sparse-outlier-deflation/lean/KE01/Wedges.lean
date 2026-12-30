import KE01.Conditional

/-! # Wedge counts for building a two-sided sampled Gram matrix

Each selected ordered pair in a row contributes a multiply-accumulate
term, even when several rows have the same pair or the final value cancels.
The second selector may use all information from the first. The history
containing the first draw can lose mass. It is never renormalized.

The first estimate uses only conditional marginals and the product law
of the first selector. For a ridge score we further split its exact
variational value into a fixed part and a sampled residual. This improves
the coefficient two on the row-square term to one. -/

noncomputable section
open Matrix Finset
namespace KE01.TracePower
open Stack
variable {m n L d : ℕ}

namespace Rates

theorem mixed (r : Rates n) (i j : Fin n) :
    r.law.avg (fun z => bit (z i) * r.wt z j) = if j = i then 1 else r.p i := by
  by_cases hij : j = i
  · subst j
    have he (z : Bits n) : bit (z i) * r.wt z i = r.wt z i := by
      cases h : z i <;> simp [bit, wt, h]
    simp [he, unit_mean]
  let f : Fin n → Bool → ℝ := fun k b =>
    r.prob k b * (if k = i then bit b else 1) *
      (if k = j then (r.p j)⁻¹ * bit b else 1)
  have h₁ (z : Bits n) : ∏ k, f k (z k) = r.law.mass z * (bit (z i) * r.wt z j) := by
    simp only [f, prod_mul_distrib, law]
    simp [wt, bit]
  have h₂ (k : Fin n) : ∑ b, f k b = if k = i then r.p i else 1 := by
    by_cases hi : k = i
    · subst k
      simp [f, Ne.symm hij, prob, bit]
    by_cases hj : k = j
    · subst k
      simp [f, hij, prob, bit, (r.pos j).ne']
    · simp [f, hi, hj, prob, bit]
  have h := Fintype.prod_sum (κ := fun _ => Bool) f
  simp only [h₁, h₂] at h
  simpa [History.avg,hij] using h.symm

theorem mixed_le (r : Rates n) (i j : Fin n) :
    r.law.avg (fun z => bit (z i) * r.wt z j) ≤ r.p i + if j = i then 1 else 0 := by
  rw [mixed]
  split <;> linarith only [r.pos i]

/-- Exact mixed moment, including the diagonal correction 1 − pᵢ.
No upper bound on inverse selection probabilities is used. -/
theorem mixed_sum (r : Rates n) (i : Fin n) (f : Vec n) :
    r.law.avg (fun z => bit (z i) * ∑ j, r.wt z j * f j) =
      r.p i * (∑ j, f j) + (1-r.p i)*f i := by
  have h₁ (z : Bits n) : bit (z i) * ∑ j, r.wt z j * f j =
      ∑ j, f j * (bit (z i) * r.wt z j) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp only [h₁, History.exchange, History.scale, mixed]
  have h₂ (j : Fin n) :
      f j * (if j = i then 1 else r.p i) =
      r.p i * f j + if j = i then (1-r.p i)*f j else 0 := by
    split <;> ring
  simp only [h₂, sum_add_distrib, ← Finset.mul_sum]
  simp

end Rates

namespace Wedges
variable {Λ : Type} [Fintype Λ] {h D v : ℝ} {a b e : Vec n} {f : Mat n}
variable {r : Rates n} {p : History (Bits n)}
variable {q : Bits n → History Λ} {β : Bits n → Λ → Bits n}

/-- The column indices occurring in an individual input row. -/
def row (A : Rect m n) (i : Fin m) : Finset (Fin n) := univ.filter fun j => A i j ≠ 0

/-- Number of ordered products, with multiplicity over rows. -/
def count (A : Rect m n) (z y : Bits n) : ℕ :=
  ∑ i, kept (row A i ×ˢ row A i) z y

/-- Actual two-stage experiment, including possible loss of mass in
either stage. The second mask is an arbitrary function of both draws. -/
def expected (A : Rect m n) (p : History (Bits n))
    (q : Bits n → History Λ) (β : Bits n → Λ → Bits n) : ℝ :=
  (branch p q).avg fun w => (count A w.1 (β w.1 w.2) : ℝ)

def budget (A : Rect m n) (h : ℝ) (a b : Vec n) : ℝ :=
  ∑ i, (h^2*(∑ c ∈ row A i, a c)*(∑ d ∈ row A i, b d) + h*(∑ d ∈ row A i, a d))

/-- Conditional inclusion bounds are required only at surviving
outcomes of the first selector. Dead histories contribute zero. -/
def Conditional (p : History (Bits n)) (q : Bits n → History Λ)
    (β : Bits n → Λ → Bits n) (r : Rates n) (h : ℝ) (e : Vec n) (f : Mat n) : Prop :=
  ∀ z, 0 < p.mass z → ∀ d,
    (q z).avg (fun w => bit (β z w d)) ≤ h*(e d + ∑ j, r.wt z j * f j d)

theorem pair (hp : Dominated p r.law) (hh : 0 ≤ h) (hr : ∀ i, r.p i ≤ h*a i)
    (he : ∀ i, 0 ≤ e i) (hf : ∀ j i, 0 ≤ f j i)
    (hb : ∀ i, e i + ∑ j, f j i ≤ b i) (hq : Conditional p q β r h e f)
    (c d : Fin n) :
    p.avg (fun z => bit (z c) * (q z).avg (fun w => bit (β z w d))) ≤
      h^2*a c*b d + h*f c d := by
  let F (z : Bits n) := bit (z c) * (h * (e d + ∑ j, r.wt z j * f j d))
  have h₀ (z : Bits n) : 0 ≤ F z := by
    refine mul_nonneg (bit_nn _) (mul_nonneg hh (add_nonneg (he d) ?_))
    refine sum_nonneg fun j _ => mul_nonneg ?_ (hf j d)
    unfold Rates.wt
    split
    · exact inv_nonneg.mpr (r.pos j).le
    · exact le_rfl
  refine le_trans ?_ ((hp.avg F h₀).trans ?_)
  · refine sum_le_sum fun z _ => ?_
    rcases (p.nn z).eq_or_lt with hz|hz
    · simp [← hz]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hq z hz d) (bit_nn _)) hz.le
  · have hh' (z : Bits n) : F z =
        h*(e d*bit (z c) + bit (z c)*(∑ j, r.wt z j * f j d)) := by unfold F; ring
    rw [show F = _ from funext hh',History.scale,History.add,History.scale,r.marginal]
    rw [r.mixed_sum c (fun j => f j d)]
    have hnn : 0 ≤ e d + ∑ j, f j d := add_nonneg (he d) (sum_nonneg fun j _ => hf j d)
    have hu := mul_le_mul (hr c) (hb d) hnn ((r.pos c).le.trans (hr c))
    linarith only [mul_le_mul_of_nonneg_left hu hh,
      mul_nonneg hh (mul_nonneg (r.pos c).le (hf c d))]

/-- A row-square bound using separate upper bounds on the total mass
of the conditional estimate and its sampled part. -/
theorem general (A : Rect m n) (hp : Dominated p r.law)
    (hh : 0 ≤ h) (hr : ∀ i, r.p i ≤ h*a i)
    (he : ∀ i, 0 ≤ e i) (hf : ∀ j i, 0 ≤ f j i)
    (hs : ∀ i, ∑ j, f j i ≤ a i) (hb : ∀ i, e i + ∑ j, f j i ≤ b i)
    (hq : Conditional p q β r h e f) :
    expected A p q β ≤ budget A h a b := by
  unfold expected budget
  rw [branch_avg]
  simp only [count,Nat.cast_sum,History.exchange]
  refine sum_le_sum fun i _ => ?_
  let I := row A i
  have hex := expected_kept (I ×ˢ I) p q (fun z => z) β
  refine hex.le.trans ?_
  rw [sum_product]
  refine (sum_le_sum fun c (_ : c ∈ I) => sum_le_sum fun d (_ : d ∈ I) =>
    pair hp hh hr he hf hb hq c d).trans ?_
  simp only [sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := I) (t := I) (f := fun c d => f c d)]
  have hu (d) (_ : d ∈ I) : ∑ c ∈ I, f c d ≤ a d :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun c _ _ => hf c d)).trans (hs d)
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (sum_le_sum hu) hh)
  rw [← Finset.sum_mul,← Finset.mul_sum]

/-- In particular one may take the same bound on the fixed and sampled
parts separately. Set p = r.law for the unfiltered first selector. -/
theorem conditional_count (A : Rect m n) (hp : Dominated p r.law)
    (hh : 0 ≤ h) (hr : ∀ i, r.p i ≤ h*a i)
    (hf : ∀ j i, 0 ≤ f j i) (hs : ∀ i, ∑ j, f j i ≤ a i)
    (hq : Conditional p q β r h a f) :
    expected A p q β ≤ ∑ i, (2*h^2*(∑ c ∈ row A i, a c)^2 + h*∑ c ∈ row A i, a c) := by
  have ha (i) : 0 ≤ a i := (sum_nonneg fun j _ => hf j i).trans (hs i)
  have hu := general (b := fun i => 2*a i) A hp hh hr ha hf hs
    (fun i => by linarith only [hs i]) hq
  refine hu.trans_eq (sum_congr rfl fun i _ => ?_)
  rw [← Finset.mul_sum]
  ring

/-- A sufficient condition local to each input row. -/
theorem local_square {A : Rect m n} (hD : 1 ≤ D) (ha : ∀ i, 0 ≤ a i)
    (ha' : ∀ i, a i ≤ 1/D) (hw : ∀ i, (rowWidth A i : ℝ) ≤ D^2) (i : Fin m) :
    (∑ c ∈ row A i, a c)^2 ≤ (rowWidth A i : ℝ) ∧
    (∑ c ∈ row A i, a c) ≤ (rowWidth A i : ℝ) := by
  have hd : 0 < D := by linarith
  have hs : ∑ c ∈ row A i, a c ≤ (rowWidth A i : ℝ)/D := by
    refine (sum_le_sum fun c (_ : c ∈ row A i) => ha' c).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,mul_one_div]
    rfl
  refine ⟨(pow_le_pow_left₀ (sum_nonneg fun c _ => ha c) hs 2).trans ?_,
    hs.trans (div_le_self (by positivity) hD)⟩
  rw [div_pow, div_le_iff₀ (by positivity), sq (rowWidth A i : ℝ)]
  exact mul_le_mul_of_nonneg_left (hw i) (by positivity)

theorem budget_linear {A : Rect m n} {t : ℝ} (hh : 1 ≤ h) (ht : 0 ≤ t)
    (hs : ∀ i, (∑ c ∈ row A i, a c)^2 ≤ (rowWidth A i : ℝ) ∧
      (∑ c ∈ row A i, a c) ≤ (rowWidth A i : ℝ)) :
    budget A h a (fun i => t*a i) ≤ (t+1)*h^2*nnz A := by
  have hh' : 0 ≤ h := by linarith
  unfold budget nnz
  rw [Nat.cast_sum, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum]
  have h₁ := mul_le_mul_of_nonneg_left (hs i).1 (show 0 ≤ t*h^2 by positivity)
  have h₂ := (mul_le_mul_of_nonneg_left (hs i).2 hh').trans
    (mul_le_mul_of_nonneg_right (show h ≤ h^2 by nlinarith) (by positivity))
  linarith only [h₁,h₂]

theorem conditional_linear (A : Rect m n) (hp : Dominated p r.law)
    (hh : 1 ≤ h) (hr : ∀ i, r.p i ≤ h*a i)
    (hf : ∀ j i, 0 ≤ f j i) (hs : ∀ i, ∑ j, f j i ≤ a i)
    (hq : Conditional p q β r h a f)
    (hD : 1 ≤ D) (ha' : ∀ i, a i ≤ 1/D) (hw : ∀ i, (rowWidth A i : ℝ) ≤ D^2) :
    expected A p q β ≤ 3*h^2*nnz A := by
  have ha (i) : 0 ≤ a i := (sum_nonneg fun j _ => hf j i).trans (hs i)
  have hu := general (b := fun i => 2*a i) A hp (by linarith) hr ha hf hs
    (fun i => by linarith only [hs i]) hq
  refine hu.trans ?_
  simpa only [show (2:ℝ)+1 = 3 by norm_num] using
    budget_linear hh (by norm_num : (0:ℝ) ≤ 2) (local_square hD ha ha' hw)

/-- The variational ridge bound is attained. -/
theorem split_score (X : Mat n) (hv : 0 < v) (i : Fin n) :
    ∃ w δ : Vec n, X i = Xᵀ *ᵥ w + δ ∧
      len2 w + len2 δ / v = score X v i := by
  let G := Xᵀ * X + v • (1 : Mat n)
  let x := G⁻¹ *ᵥ X i
  have hG : G.PosDef := by unfold G; rw [add_comm]; exact shifted_gram_pos X hv
  have hx : G *ᵥ x = X i := by
    unfold x
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hG.isUnit), one_mulVec]
  have he : X i = Xᵀ *ᵥ (X *ᵥ x) + v • x := by
    simpa only [G,add_mulVec,←mulVec_mulVec,smul_mulVec,one_mulVec] using hx.symm
  refine ⟨X *ᵥ x, v • x, he, ?_⟩
  have hs : score X v i = x ⬝ᵥ X i := dotProduct_comm _ _
  rw [hs, he, dotProduct_add, dotProduct_transpose_mulVec, dotProduct_smul]
  simp only [len2, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  field_simp

/-- The residual split is chosen once, before drawing the first selector.
The same split bounds every second-stage ridge score, including for
extremely small first-stage probabilities. -/
theorem ridge_split (Y : Mat n) (hv : 0 < v) :
    ∃ (e : Vec n) (f : Mat n), (∀ i, 0 ≤ e i) ∧ (∀ j i, 0 ≤ f j i) ∧
      (∀ i, e i + ∑ j, f j i = score Yᵀ v i) ∧
      ∀ (r : Rates n) (z : Bits n) (i : Fin n),
        score (r.sample Y z)ᵀ v i ≤ e i + ∑ j, r.wt z j * f j i := by
  choose w δ he hs using split_score Yᵀ hv
  let f : Mat n := Matrix.of fun j i => (δ i j)^2/v
  refine ⟨fun i => len2 (w i), f, fun i => len2_nonneg _, fun j i => ?_, ?_, ?_⟩
  · exact div_nonneg (sq_nonneg _) hv.le
  · intro i
    simpa only [len2_sum, Finset.sum_div, f, Matrix.of_apply] using hs i
  intro r z i
  have hδ := he i
  rw [transpose_transpose] at hδ
  have he' : (r.sample Y z)ᵀ i = (r.sample Y z)ᵀᵀ *ᵥ w i + r.D z *ᵥ δ i := by
    rw [transpose_transpose]
    change (r.D z * Y)ᵀ i = (r.D z * Y) *ᵥ w i + r.D z *ᵥ δ i
    rw [←mulVec_mulVec, ←mulVec_add, ←hδ]
    rfl
  refine (score_trial hv (w i) (r.D z *ᵥ δ i) he').trans_eq ?_
  congr 1
  rw [len2_sum, Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  have hw : 0 ≤ r.wt z j := by
    unfold Rates.wt
    split
    · exact inv_nonneg.mpr (r.pos j).le
    · exact le_rfl
  simp only [Rates.D, mulVec_diagonal, mul_pow, Real.sq_sqrt hw, f, Matrix.of_apply]
  ring

variable {Y : Mat n} {j : ℝ}

/-- Stopped joint and marginal estimates for sampling a symmetric operator.
The support matrix A can be just the low-row part of a factor of Y.
The additive floor j models rounding lower limits. -/
theorem ridge_estimates (A : Rect m n) (hy : Yᵀ = Y)
    (hv : 0 < v) (hh : 0 ≤ h) (hj : 0 ≤ j)
    (hp : Dominated p r.law) (hr : ∀ i, r.p i ≤ h*score Y v i + j)
    (hq : ∀ z, 0 < p.mass z → ∀ i, (q z).avg (fun w => bit (β z w i)) ≤
      h*score (r.sample Y z)ᵀ v i + j) :
    let a := fun i => h*score Y v i + j
    expected A p q β ≤ budget A 1 a a ∧
      ∀ i, p.avg (fun z => (q z).avg (fun w => bit (β z w i))) ≤ a i := by
  intro a
  obtain ⟨e,f,he,hf,hs,htrial⟩ := ridge_split Y hv
  rw [hy] at hs
  let e' : Vec n := fun i => h * e i + j
  let f' : Mat n := Matrix.of fun l i => h * f l i
  have he' (i) : 0 ≤ e' i := add_nonneg (mul_nonneg hh (he i)) hj
  have hf' (l i) : 0 ≤ f' l i := mul_nonneg hh (hf l i)
  have hs' (i) : e' i + ∑ l, f' l i = a i := by
    simp only [e',f',Matrix.of_apply,a,← hs, ← Finset.mul_sum]
    ring
  have hc : Conditional p q β r 1 e' f' := by
    intro z hz i
    refine (hq z hz i).trans ((add_le_add (mul_le_mul_of_nonneg_left (htrial r z i) hh)
      le_rfl).trans_eq ?_)
    simp only [e',f',Matrix.of_apply,mul_add, one_mul, Finset.mul_sum]
    rw [add_right_comm]
    congr 1
    exact sum_congr rfl fun l _ => by ring
  refine ⟨general A hp zero_le_one (fun i => by simpa using hr i) he' hf'
    (fun i => by linarith only [hs' i, he' i]) (fun i => (hs' i).le) hc, ?_⟩
  intro i
  let F := fun z => e' i + ∑ l, r.wt z l * f' l i
  have hn (z : Bits n) : 0 ≤ F z := by
    refine add_nonneg (he' i) (sum_nonneg fun l _ => mul_nonneg ?_ (hf' l i))
    unfold Rates.wt
    split
    · exact inv_nonneg.mpr (r.pos l).le
    · exact le_rfl
  refine le_trans ?_ ((hp.avg F hn).trans ?_)
  · refine sum_le_sum fun z _ => ?_
    rcases (p.nn z).eq_or_lt with hz|hz
    · simp [← hz]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hc z hz i) hz.le
  · unfold F
    rw [History.add,History.exchange,←hs' i]
    refine add_le_add (r.law.const (he' i)) (sum_le_sum fun l _ => ?_)
    simp only [mul_comm _ (f' l i), History.scale,Rates.unit_mean,mul_one,le_refl]

/-- Convert a uniform marginal bound K/D to a support-linear wedge bound. -/
theorem uniform_linear {A : Rect m n} {K : ℝ} (hK : 1 ≤ K) (hD : 1 ≤ D)
    (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ K/D)
    (hw : ∀ i, (rowWidth A i : ℝ) ≤ D^2) :
    budget A 1 a a ≤ 2*K^2*nnz A := by
  have hk : 0 < K := by linarith
  let b : Vec n := fun i => a i/K
  have h₁ (i) : 0 ≤ b i := div_nonneg (ha i) hk.le
  have h₂ (i) : b i ≤ 1/D := by
    unfold b
    rw [div_le_iff₀ hk,one_div, inv_mul_eq_div]
    exact ha' i
  have hu := budget_linear hK zero_le_one (local_square hD h₁ h₂ hw)
  have he : budget A 1 a a = budget A K b (fun i => 1*b i) := by
    apply sum_congr rfl
    intro i _
    simp only [b,one_mul,← Finset.sum_div,one_pow]
    field_simp
  rw [he]
  simpa only [one_add_one_eq_two] using hu

/-- A probe-conditioned Bernoulli draw with only the surviving outcomes.
We only require dominance by the original experiment, even after other
path-dependent thinning or capping. -/
def liveSlice (P : History (Probes L d × Bits n)) (R : Probes L d → Rates n)
    (s : Probes L d) : History (Bits n) where
  mass z := if 0 < P.mass (s,z) then (R s).law.mass z else 0
  nn z := by split <;> simp [(R s).law.nn z]
  total := by
    refine le_trans (sum_le_sum ?_) (R s).law.total
    intro z _
    split <;> simp [(R s).law.nn z]

variable {P : History (Probes L d × Bits n)} {R : Probes L d → Rates n}

theorem liveSlice_pos {s : Probes L d} {z : Bits n}
    (hz : 0 < (liveSlice P R s).mass z) : 0 < P.mass (s,z) := by
  simp only [liveSlice] at hz
  split at hz
  · assumption
  · exact (lt_irrefl _ hz).elim

theorem liveSlice_dom (P : History (Probes L d × Bits n)) (R : Probes L d → Rates n)
    (s : Probes L d) : Dominated (liveSlice P R s) (R s).law := by
  intro z
  simp only [liveSlice]
  split <;> simp [(R s).law.nn z]

theorem of_liveSlice {F : Probes L d × Bits n → ℝ} {B : ℝ}
    (hp : Dominated P (experiment R)) (hF : ∀ w, 0 ≤ F w) (hB : 0 ≤ B)
    (hb : ∀ s, (∃ z, 0 < P.mass (s,z)) →
      (liveSlice P R s).avg (fun z => F (s,z)) ≤ B) : P.avg F ≤ B := by
  have hs : Dominated P (branch (signsLaw L d) (liveSlice P R)) := by
    rintro ⟨s,z⟩
    rw [branch_mass]
    simp only [liveSlice]
    split
    · simpa only [experiment,History.extend,↓reduceIte,mul_one] using hp (s,z)
    next hn => rw [mul_zero]; exact le_of_not_gt hn
  refine (hs.avg F hF).trans ?_
  rw [branch_avg]
  refine ((signsLaw L d).mono ?_).trans ((signsLaw L d).const hB)
  intro s
  by_cases h : ∃ z, 0 < P.mass (s,z)
  · exact hb s h
  · have hn (z : Bits n) : ¬0 < P.mass (s,z) := fun hz => h ⟨z,hz⟩
    simp [History.avg,liveSlice,hn,hB]

/-- Joint and one-coordinate estimates for the actual mixed law of
random signs followed by independent rounded Bernoulli draws. -/
theorem probe_estimates (A : Rect m n) (hy : Yᵀ = Y)
    (hv : 0 < v) (hh : 0 ≤ h) (hj : 0 ≤ j)
    (Q : Probes L d × Bits n → History Λ)
    (B : Probes L d × Bits n → Λ → Bits n)
    (hp : Dominated P (experiment R))
    (hr : ∀ w, 0 < P.mass w → ∀ i, (R w.1).p i ≤ h*score Y v i + j)
    (hq : ∀ w, 0 < P.mass w → ∀ i, (Q w).avg (fun t => bit (B w t i)) ≤
      h*score ((R w.1).sample Y w.2)ᵀ v i + j) :
    let a := fun i => h*score Y v i + j
    (branch P Q).avg (fun w => (count A w.1.2 (B w.1 w.2) : ℝ)) ≤ budget A 1 a a ∧
    ∀ i, (branch P Q).avg (fun w => bit (B w.1 w.2 i)) ≤ a i := by
  intro a
  have ha (i) : 0 ≤ a i := add_nonneg (mul_nonneg hh (score_nn Y hv i)) hj
  have hb : 0 ≤ budget A 1 a a := by
    unfold budget
    refine sum_nonneg fun i _ => ?_
    have : 0 ≤ ∑ c ∈ row A i, a c := sum_nonneg fun c _ => ha c
    positivity
  have hslice (s : Probes L d) (hs : ∃ z, 0 < P.mass (s,z)) :
      (liveSlice P R s).avg (fun z => (Q (s,z)).avg fun t =>
        (count A z (B (s,z) t) : ℝ)) ≤ budget A 1 a a ∧
      ∀ i, (liveSlice P R s).avg (fun z => (Q (s,z)).avg fun t => bit (B (s,z) t i)) ≤ a i := by
    obtain ⟨z,hz⟩ := hs
    have hu := ridge_estimates (q := fun z => Q (s,z)) (β := fun z => B (s,z))
      A hy hv hh hj (liveSlice_dom P R s) (hr (s,z) hz)
      (fun z hz => hq (s,z) (liveSlice_pos hz))
    simpa only [expected,branch_avg] using hu
  simp only [branch_avg]
  refine ⟨of_liveSlice hp ?_ hb (fun s hs => (hslice s hs).1), fun i =>
    of_liveSlice hp ?_ (ha i) (fun s hs => (hslice s hs).2 i)⟩
  · exact fun w => sum_nonneg fun t _ => mul_nonneg ((Q w).nn t) (Nat.cast_nonneg _)
  · exact fun w => sum_nonneg fun t _ => mul_nonneg ((Q w).nn t) (bit_nn _)

/-- Two actual probe experiments, using zero padding to keep all spaces
fixed. The output approximations are stated in unpadded coordinates. -/
abbrev Draw (L n : ℕ) := Probes L (n+n) × Bits n

variable {u g θ α φ : ℝ} {t : ℕ}

def first (R : Probes L (n+n) → Rates n) (Y : Mat n) (w : Draw L n) :=
  (R w.1).S w.2 * Y

def secondInput (R : Probes L (n+n) → Rates n) (Y : Mat n) (w : Draw L n) :=
  ((R w.1).sample Y w.2)ᵀ

def success (R : Probes L (n+n) → Rates n)
    (T : Draw L n → Probes L (n+n) → Rates n) (Y : Mat n) (u : ℝ)
    (w : Draw L n × Draw L n) : Prop :=
  Approx Y (first R Y w.1) u ∧
    Approx (first R Y w.1)ᵀ ((T w.1 w.2.1).S w.2.2 * (first R Y w.1)ᵀ) u

theorem unpad {R : Probes L (n+n) → Rates n} {w : Draw L n} {S : Rect m n}
    (h : Approx (secondInput R Y w) (S * secondInput R Y w) u) :
    Approx (first R Y w)ᵀ (S * (first R Y w)ᵀ) u := by
  intro x
  have he : secondInput R Y w = (first R Y w)ᵀ * (pad w.2)ᵀ := by
    unfold secondInput first
    rw [←Rates.pad_sample,transpose_mul]
  have ht : (pad w.2)ᵀ *ᵥ (pad w.2 *ᵥ x) = x := by rw [mulVec_mulVec,pad_gram,one_mulVec]
  simpa only [Stack.ridge,he,←mulVec_mulVec,pad_len,ht] using h (pad w.2 *ᵥ x)

theorem samples (A : Rect m n) (hy : Yᵀ = Y) (Q : Mat n) (U : Draw L n → Mat n)
    (hu : 0 < u) (hg : 1 ≤ g) (ha : α^2 = g*u) (ht : 0 < θ)
    (hQ : Accuracy Y Q (g*u) θ)
    (hU : ∀ w, let R := probeRates Y Q α g φ L t
               Approx Y (first R Y w) u → Accuracy (secondInput R Y w) (U w) (g*u) θ)
    (hs : θ^2 * (n+n : ℕ) ≤ 1/400) (hL : 10 ≤ L) (hn : n ≤ 2^L)
    (hf : (1/4)^t ≤ φ) (hf' : φ ≤ 1) :
    let R := probeRates Y Q α g φ L t
    let T := fun w => probeRates (secondInput R Y w) (U w) α g φ L t
    let a := fun i => multiplier L g * score Y (g*u) i + 4*φ
    ∃ p : History (Draw L n × Draw L n),
      Dominated p (branch (experiment R) (fun w => experiment (T w))) ∧
      1 - 4*allowance L ≤ totalMass p ∧
      (∀ w, 0 < p.mass w → success R T Y u w) ∧
      p.avg (fun w => (count A w.1.2 w.2.2 : ℝ)) ≤ budget A 1 a a ∧
      (∀ i, p.avg (fun w => bit (w.1.2 i)) ≤ a i) ∧
      ∀ i, p.avg (fun w => bit (w.2.2 i)) ≤ a i := by
  intro R T a
  have hv : 0 < g*u := mul_pos (by linarith) hu
  have hh := multiplier_nn L hg
  have hφ : 0 < φ := lt_of_lt_of_le (by positivity) hf
  have hj : 0 ≤ 4*φ := by positivity
  obtain ⟨bad,hbad,hw⟩ := sample_step Y Q hu hg ha hQ.1 ht hQ.2 hs hL hn hn hf hf'
  let p := survivors R bad
  have hdom : Dominated p (experiment R) := survivors_dominated _ _
  have hm : 1 - 2*allowance L ≤ totalMass p := by
    have hsum : totalMass p + ∑ w ∈ bad, (experiment R).mass w = 1 := survivors_total _ _
    have hle : ∑ w ∈ bad, (experiment R).mass w ≤ 2 * allowance L := by
      refine hbad.trans_eq ?_
      unfold allowance
      ring
    linarith only [hle,hsum]
  have hok (w) (hw' : 0 < p.mass w) : w ∉ bad := by
    intro he
    simp [p,survivors,he] at hw'
  have happ (w) (hw' : 0 < p.mass w) : Approx Y (first R Y w) u :=
    (hw w (hok w hw')).2
  obtain ⟨q,hq,hqm,happ',hbit,_⟩ := conditional_live p (secondInput R Y) U hu hg ha ht
    (fun w hw => hU w (happ w hw)) hs hL hn hn hf hf'
  have hr (w) (hw' : 0 < p.mass w) (i) : (R w.1).p i ≤ a i :=
    ((hw w (hok w hw')).1 i).2.2.1
  obtain ⟨hcost,hsecond⟩ := probe_estimates A hy hv hh hj q (fun _ w => w.2)
    hdom hr (fun w _ => hbit w)
  refine ⟨branch p q,hdom.branch_mono hq,?_,?_,hcost,?_,hsecond⟩
  · have hδ := allowance_nn L
    have hb := branch_loss (p := p) (q := q) (by positivity : 0 ≤ 2*allowance L) hqm
    linarith only [hm,hb]
  · intro w hw'
    exact ⟨happ _ (branch_pos hw').1,unpad (happ' _ _ (branch_pos hw').2)⟩
  · intro i
    refine (branch_old p q (fun w => bit (w.2 i)) (fun _ => bit_nn _)).trans ?_
    exact survivors_bit R bad i (add_nonneg (mul_nonneg hh (score_nn Y hv i)) hj)
      (fun w hw' => ((hw w hw').1 i).2.2.1)

/-! ## Arithmetic of the low-row construction

Filter each stored row twice, then form the Cartesian product of
the two *filtered* lists. The pair count is available as a sum of
products of list lengths before arithmetic on any pair. -/

/-- Selected support of one row, using only the stored coordinates. -/
def active (A : Rect m n) (i : Fin m) (z : Bits n) :=
  ((encode A).slot i).filter fun c => z c

def pairs (A : Rect m n) (i : Fin m) (z y : Bits n) :=
  active A i z ×ˢ active A i y

theorem pairs_card (A : Rect m n) (i : Fin m) (z y : Bits n) :
    (pairs A i z y).card = kept (row A i ×ˢ row A i) z y := by
  apply congrArg Finset.card
  ext p
  simp [pairs,active,encode,row,and_assoc,and_comm,and_left_comm]

theorem count_before (A : Rect m n) (z y : Bits n) :
    count A z y = ∑ i, (active A i z).card * (active A i y).card := by
  simp only [count,← pairs_card,pairs,card_product]

/-- Sparse accumulation into coordinates named by their original indices.
The diagonal multipliers are inputs. Each emitted term is three products
and one addition to its own coordinate, including a first addition to zero.
All unmentioned coordinates are implicit zeros. -/
def assemble (A : Rect m n) (z y : Bits n) (w v : Vec n) : Work (Mat n) :=
  ⟨∑ i, ∑ p ∈ pairs A i z y, Matrix.single p.1 p.2
    ((w p.1 * A i p.1) * (A i p.2 * v p.2)),
    ∑ i, ∑ _p ∈ pairs A i z y, 4⟩

theorem assemble_ops (A : Rect m n) (z y : Bits n) (w v : Vec n) :
    (assemble A z y w v).ops = 4 * count A z y := by
  simp [assemble,count,pairs_card,Finset.mul_sum,mul_comm]

theorem assemble_val (A : Rect m n) (z y : Bits n) (w v : Vec n)
    (hw : ∀ c, z c = false → w c = 0) (hv : ∀ c, y c = false → v c = 0) :
    (assemble A z y w v).val = diagonal w * (Aᵀ * A) * diagonal v := by
  ext c d
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [assemble, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (c,d)]
  · simp [mul_assoc]
  · rintro ⟨c',d'⟩ _ hn
    by_cases hc : c' = c
    · subst c'
      have hd : d' ≠ d := fun hd => hn (by rw [hd])
      simp [hd]
    · simp [hc]
  · intro hn
    by_cases hz : z c = false
    · simp [hw c hz]
    by_cases hy : y d = false
    · simp [hv d hy]
    by_cases hc : A i c = 0
    · simp [hc]
    by_cases hd : A i d = 0
    · simp [hd]
    exact (hn (by simp [pairs,active,encode,hc,hd,
      Bool.eq_true_of_not_eq_false hz,Bool.eq_true_of_not_eq_false hy])).elim

/-- Compact relabelling of both selected index sets. The outer
multiplications in this equality simply gather stored coordinates. -/
theorem assemble_compact (A : Rect m n) (z y : Bits n) (r s : Rates n) :
    let w := fun c => Real.sqrt (r.wt z c)
    let v := fun c => Real.sqrt (s.wt y c)
    (pad z)ᵀ * (assemble A z y w v).val * pad y = r.S z * (Aᵀ*A) * (s.S y)ᵀ := by
  intro w v
  rw [assemble_val A z y w v (by intro c hc; simp [w,Rates.wt,hc])
    (by intro c hc; simp [v,Rates.wt,hc])]
  change (pad z)ᵀ * (r.D z * (Aᵀ*A) * s.D y) * pad y = _
  have ht : s.D y = (s.S y)ᵀ * (pad y)ᵀ := by
    rw [← transpose_mul,Rates.pad_S]
    simp [Rates.D]
  rw [←r.pad_S,ht]
  simp only [Matrix.mul_assoc, pad_gram, Matrix.mul_one]
  rw [← Matrix.mul_assoc, pad_gram, Matrix.one_mul]

end Wedges
end KE01.TracePower

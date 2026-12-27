module
public import Mathlib
@[expose] public section
/-!
The coordinate descaling in the six-contact obstruction, at the level of
an arbitrary finite projection with sparse probe vectors.  This file
starts from the normalized incidence and stationarity equations.
-/
noncomputable section
open Matrix Finset
namespace RA18.Curvature

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The stationary projection data.  The support of each probe may be
strictly smaller than its prescribed incidence set. -/
structure Data (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] where
  P : Matrix ι ι ℝ
  z : κ → ι → ℝ
  w : κ → ℝ
  symm : ∀ t u, P t u = P u t
  idem : P * P = P
  unit : ∀ i, z i ⬝ᵥ z i = 1
  pos : ∀ i, 0 < w i
  lt : ∀ i, w i < 1
  support : ∀ i t, z i t ≠ 0 → (P *ᵥ z i) t = w i * z i t
  balance : ∀ t, (∑ i, ((P *ᵥ z i) t)^2) = ∑ i, w i * (z i t)^2
  cover : ∀ t, ∃ i, z i t ≠ 0
  mass : (∑ i, w i) < P.trace
  pairs : ∀ t u, t ≠ u → P t u ^ 2 < (1-P t t)*(1-P u u)

namespace Data
variable (D : Data ι κ)

def N := 1 - D.P
def c (i : κ) (t : ι) := D.z i t ^ 2
def b (i : κ) (t : ι) := ((D.P *ᵥ D.z i) t)^2
def cost (P : Matrix ι ι ℝ) (z : κ → ι → ℝ) := ∑ i, z i ⬝ᵥ (P *ᵥ z i)

omit [DecidableEq ι] in
lemma proj_dot (P : Matrix ι ι ℝ) (hs : ∀ i j, P i j = P j i)
    (hi : P*P=P) (t u : ι) : P t ⬝ᵥ P u = P t u := by
  have h : (P*P) t u = P t u := by rw [hi]
  rw [← h,Matrix.mul_apply,dotProduct]
  exact sum_congr rfl fun j _ => by rw [hs u j]

omit [DecidableEq ι] in
lemma norm_dot (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg fun _ _ => mul_self_nonneg _

lemma symN (t u : ι) : D.N t u = D.N u t := by
  simp only [N,Matrix.sub_apply,Matrix.one_apply,D.symm t u,eq_comm (a:=t)]
lemma idemN : D.N*D.N=D.N := by
  unfold N
  rw [sub_mul,mul_sub,mul_sub,one_mul,one_mul,mul_one,D.idem]
  abel
lemma n_dot (t u : ι) : D.N t ⬝ᵥ D.N u = D.N t u :=
  proj_dot D.N D.symN D.idemN t u

lemma p_dot (t u : ι) : D.P t ⬝ᵥ D.P u = D.P t u :=
  proj_dot D.P D.symm D.idem t u

lemma diagN (t : ι) : D.N t t = 1 - D.P t t := by simp [N]
lemma diag_nn (t : ι) : 0 ≤ 1-D.P t t := by
  rw [← D.diagN,← D.n_dot]
  exact norm_dot _

lemma energy (i : κ) : D.z i ⬝ᵥ (D.P *ᵥ D.z i) = D.w i := by
  calc
    _ = D.w i * (D.z i ⬝ᵥ D.z i) := by
      rw [dotProduct,dotProduct,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases h : D.z i j = 0
      · simp [h]
      rw [D.support i j h]
      ring
    _ = D.w i := by rw [D.unit,mul_one]

lemma old_cost : cost D.P D.z = ∑ i, D.w i :=
  sum_congr rfl fun i _ => D.energy i

private lemma n_norm (i : κ) :
    (D.N *ᵥ D.z i) ⬝ᵥ (D.N *ᵥ D.z i) = 1-D.w i := by
  have h : D.Nᵀ = D.N := by ext a b; exact D.symN b a
  rw [dotProduct_mulVec,← mulVec_transpose,h,mulVec_mulVec,D.idemN]
  rw [dotProduct_comm,N,sub_mulVec,one_mulVec,dotProduct_sub,D.energy,D.unit]

private lemma n_component (i : κ) (t : ι) (h : D.z i t ≠ 0) :
    D.N t ⬝ᵥ (D.N *ᵥ D.z i) = (1-D.w i)*D.z i t := by
  change (D.N *ᵥ (D.N *ᵥ D.z i)) t = _
  rw [mulVec_mulVec,D.idemN,N,sub_mulVec,one_mulVec,Pi.sub_apply,D.support i t h]
  ring

lemma remainder (i : κ) (t : ι) (h : D.z i t ≠ 0) :
    let x := D.N t - (D.z i t) • (D.N *ᵥ D.z i)
    x ⬝ᵥ x = 1-D.P t t - (1-D.w i)*D.c i t := by
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm (D.N *ᵥ D.z i) (D.N t),D.n_component i t h,D.n_dot,D.diagN,D.n_norm,c]
  ring

lemma residual (i : κ) (t : ι) :
    (1-D.w i)*D.c i t ≤ 1-D.P t t := by
  by_cases h : D.z i t = 0
  · simpa [c,h] using D.diag_nn t
  have hr := D.remainder i t h
  exact sub_nonneg.mp (hr ▸ norm_dot _)


private lemma align (i : κ) (t : ι) (h : D.z i t ≠ 0)
    (he : (1-D.w i)*D.c i t = 1-D.P t t) :
    D.N t = (D.z i t) • (D.N *ᵥ D.z i) := by
  let x := D.N t - (D.z i t) • (D.N *ᵥ D.z i)
  have hz : x ⬝ᵥ x = 0 := by
    rw [D.remainder i t h,he,sub_self]
  apply sub_eq_zero.mp
  ext s
  have h0 : x s * x s ≤ x ⬝ᵥ x :=
    single_le_sum (f := fun s => x s * x s) (fun _ _ => mul_self_nonneg _) (mem_univ s)
  rw [hz] at h0
  change x s = 0
  exact sq_eq_zero_iff.mp (by rw [sq]; exact le_antisymm h0 (mul_self_nonneg _))

private lemma unique (i : κ) (he : ∀ t, D.z i t ≠ 0 → (1-D.w i)*D.c i t = 1-D.P t t)
    (t u : ι) (ht : D.z i t ≠ 0) (hu : D.z i u ≠ 0) : t = u := by
  by_contra hn
  have htu : -D.P t u = D.N t ⬝ᵥ D.N u := by
    rw [D.n_dot]
    simp [N,hn]
  rw [D.align i t ht (he t ht),D.align i u hu (he u hu),
    smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,D.n_norm] at htu
  have h := D.pairs t u hn
  rw [← he t ht,← he u hu,← neg_sq,htu,c,c] at h
  linarith only [h]

theorem strict_residual :
    ∃ t i, 0 < D.c i t ∧ (1-D.w i)*D.c i t < 1-D.P t t := by
  by_contra! hnot
  have he (i : κ) (t : ι) (h : D.z i t ≠ 0) :
      (1-D.w i)*D.c i t = 1-D.P t t :=
    le_antisymm (D.residual i t) (hnot t i (sq_pos_of_ne_zero h))
  have hz (i : κ) (t : ι) (ht : D.z i t ≠ 0) : D.c i t = 1 := by
    have h := D.unit i
    rw [dotProduct,sum_eq_single t] at h
    · exact (sq _).trans h
    · intro u _ hu
      rw [show D.z i u = 0 from by_contra fun h => hu (D.unique i (he i) u t h ht),zero_mul]
    simp
  have hcover (t : ι) : D.P t t ≤ ∑ i, D.w i * D.c i t := by
    obtain ⟨i,hi⟩ := D.cover t
    have h := he i t hi
    rw [hz i t hi] at h
    apply le_trans _ (single_le_sum (f := fun j => D.w j * D.c j t)
      (fun j _ => mul_nonneg (D.pos j).le (sq_nonneg _)) (mem_univ i))
    rw [hz i t hi]
    linarith only [h]
  apply D.mass.not_ge
  calc
    _ ≤ ∑ t, ∑ i, D.w i * D.c i t := sum_le_sum fun t _ => hcover t
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      simp only [c,sq,← mul_sum]
      change D.w i * (D.z i ⬝ᵥ D.z i) = D.w i
      rw [D.unit,mul_one]


/-- Positive coordinate dilation. -/
def scale (t : ι) (τ : ℝ) (j : ι) : ℝ :=
  if t = j then Real.sqrt (1+τ) else 1

def g (t : ι) (τ : ℝ) (i : κ) := Real.sqrt (1+τ*D.c i t)
def den (t : ι) (τ : ℝ) := 1+(1-D.P t t)*τ
def eta (t : ι) (τ : ℝ) := τ/D.den t τ
def raw (t : ι) (τ : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => D.P i j + D.eta t τ * D.P t i * D.P t j

def varied (t : ι) (τ : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => D.raw t τ i j / (scale t τ i * scale t τ j)

def probe (t : ι) (τ : ℝ) (i : κ) (j : ι) := scale t τ j * D.z i j / D.g t τ i

variable (t : ι) (τ : ℝ)

omit [Fintype ι] in
lemma scale_pos (hτ : 0 ≤ τ) (j : ι) : 0 < scale t τ j := by
  unfold scale
  split <;> positivity

lemma den_pos (hτ : 0 ≤ τ) : 0 < D.den t τ :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (D.diag_nn t) hτ)

lemma g_pos (hτ : 0 ≤ τ) (i : κ) : 0 < D.g t τ i := by
  unfold g c
  positivity

lemma g_sq (hτ : 0 ≤ τ) (i : κ) : D.g t τ i ^ 2 = 1+τ*D.c i t := by
  rw [g,Real.sq_sqrt]
  unfold c
  positivity

lemma probe_support (hτ : 0 ≤ τ) (i : κ) (j : ι) :
    D.probe t τ i j = 0 ↔ D.z i j = 0 := by
  simp [probe,div_eq_zero_iff,(D.g_pos t τ hτ i).ne',(scale_pos t τ hτ j).ne']

lemma probe_unit (hτ : 0 ≤ τ) (i : κ) :
    D.probe t τ i ⬝ᵥ D.probe t τ i = 1 := by
  have hg := D.g_pos t τ hτ i
  have he (j : ι) : (scale t τ j)^2*D.z i j^2 =
      D.z i j*D.z i j + if t=j then τ*D.c i t else 0 := by
    by_cases h : t=j
    · subst j
      simp only [scale,ite_true,Real.sq_sqrt (by positivity : (0:ℝ)≤1+τ),c]
      ring
    simp [scale,h,sq]
  simp only [dotProduct,probe,← sq,div_pow,mul_pow,he,← sum_div,sum_add_distrib]
  rw [div_eq_iff (sq_pos_of_pos hg).ne',one_mul,D.g_sq t τ hτ i]
  simp only [sum_ite_eq,mem_univ,ite_true]
  simp only [sq]
  exact congrArg (fun a => a + τ*D.c i t) (D.unit i)

lemma raw_symm (j k : ι) : D.raw t τ j k = D.raw t τ k j := by
  simp only [raw,of_apply,D.symm j k]; ring

lemma varied_symm (j k : ι) : D.varied t τ j k = D.varied t τ k j := by
  simp only [varied,of_apply,D.raw_symm t τ j k,mul_comm]

lemma raw_dot (j k : ι) : D.raw t τ j ⬝ᵥ D.raw t τ k =
    D.P j k + (2*D.eta t τ + D.eta t τ ^ 2 * D.P t t)*D.P t j*D.P t k := by
  have h (i : ι) : D.raw t τ i = D.P i + (D.eta t τ * D.P t i) • D.P t := rfl
  rw [h,h]
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,D.p_dot]
  rw [D.symm j t]
  ring

lemma raw_t (j : ι) : D.raw t τ j t = D.P t j*(1+D.eta t τ*D.P t t) := by
  simp only [raw,of_apply,D.symm j t]
  ring

omit [DecidableEq ι] in
private lemma coef_id (a τ : ℝ) (hτ : 0 ≤ τ) (ha : 0 ≤ 1-a) :
    let e := τ/(1+(1-a)*τ)
    2*e + e^2*a - τ/(1+τ)*(1+e*a)^2 = e := by
  have h : 0 < 1+(1-a)*τ := by positivity
  dsimp only
  field_simp
  ring

private lemma scale_sum (hτ : 0 ≤ τ) (f : ι → ℝ) :
    ∑ j, f j / scale t τ j ^ 2 = (∑ j, f j) - τ/(1+τ)*f t := by
  have h (j : ι) : f j / scale t τ j ^ 2 =
      f j - if t=j then τ/(1+τ)*f t else 0 := by
    by_cases e : t=j
    · subst j
      simp only [scale,ite_true,Real.sq_sqrt (by positivity : (0:ℝ)≤1+τ)]
      field_simp
      ring
    simp [scale,e]
  simp only [h,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true]

lemma varied_idem (hτ : 0 ≤ τ) : D.varied t τ * D.varied t τ = D.varied t τ := by
  ext j k
  rw [Matrix.mul_apply]
  have he (a : ι) : D.varied t τ j a * D.varied t τ a k =
      (D.raw t τ j a * D.raw t τ k a / scale t τ a ^ 2) /
        (scale t τ j * scale t τ k) := by
    simp only [varied,of_apply,D.raw_symm t τ a k]
    ring
  simp only [he,← sum_div]
  rw [scale_sum t τ hτ (fun a => D.raw t τ j a * D.raw t τ k a)]
  change (D.raw t τ j ⬝ᵥ D.raw t τ k - _)/_ = D.raw t τ j k / _
  rw [D.raw_dot,D.raw_t,D.raw_t]
  have h : 2*D.eta t τ + D.eta t τ^2*D.P t t -
      τ/(1+τ)*(1+D.eta t τ*D.P t t)^2 = D.eta t τ :=
    coef_id _ _ hτ (D.diag_nn t)
  congr 1
  simp only [raw,of_apply]
  linarith only [congrArg (fun e => e*D.P t j*D.P t k) h]


lemma varied_trace (hτ : 0 ≤ τ) : (D.varied t τ).trace = D.P.trace := by
  change ∑ j, D.raw t τ j j / (scale t τ j * scale t τ j) = D.P.trace
  simp only [← sq]
  rw [scale_sum t τ hτ (fun j => D.raw t τ j j)]
  have hh : (∑ j, D.raw t τ j j) = D.P.trace + D.eta t τ * D.P t t := by
    simp only [raw,of_apply,sum_add_distrib,mul_assoc,← mul_sum]
    change D.P.trace + D.eta t τ * (D.P t ⬝ᵥ D.P t) = _
    rw [D.p_dot]
  rw [hh,D.raw_t]
  have h := D.den_pos t τ hτ
  simp only [eta]
  field_simp
  unfold den
  ring

lemma raw_energy (i : κ) : D.z i ⬝ᵥ (D.raw t τ *ᵥ D.z i) =
    D.w i + D.eta t τ * D.b i t := by
  have h : D.raw t τ *ᵥ D.z i =
      D.P *ᵥ D.z i + (D.eta t τ * (D.P t ⬝ᵥ D.z i)) • D.P t := by
    ext j
    have e : D.raw t τ j = D.P j + (D.eta t τ * D.P t j) • D.P t := rfl
    change D.raw t τ j ⬝ᵥ D.z i = D.P j ⬝ᵥ D.z i + D.eta t τ * (D.P t ⬝ᵥ D.z i) * D.P t j
    rw [e,add_dotProduct,smul_dotProduct,smul_eq_mul]
    ring
  rw [h,dotProduct_add,dotProduct_smul,smul_eq_mul,D.energy,dotProduct_comm (D.z i) (D.P t)]
  change _ = D.w i + D.eta t τ * (D.P t ⬝ᵥ D.z i)^2
  ring

lemma varied_energy (hτ : 0 ≤ τ) (i : κ) :
    D.probe t τ i ⬝ᵥ (D.varied t τ *ᵥ D.probe t τ i) =
      (D.w i + D.eta t τ * D.b i t)/(1+τ*D.c i t) := by
  rw [← D.raw_energy,← D.g_sq t τ hτ i]
  simp only [dotProduct,mulVec,mul_sum,sum_div]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  have hj := scale_pos t τ hτ j
  have hk := scale_pos t τ hτ k
  have hg := D.g_pos t τ hτ i
  simp only [varied,probe,of_apply]
  field_simp

omit [DecidableEq ι] in
private lemma scalar_cost (w a b c τ : ℝ) (ht : 0 ≤ τ) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (h : b*c = w^2*c^2) :
    (1+a*τ)*((w + τ/(1+a*τ)*b)/(1+τ*c) - w) =
      τ*(b-w*c) + τ^2 * (w*c*((1-w)*c-a)/(1+τ*c)) := by
  have h1 : 0 < 1+a*τ := by positivity
  have h2 : 0 < 1+τ*c := by positivity
  rw [mul_sub,← mul_div_assoc,mul_add,← mul_assoc,mul_div_cancel₀ _ h1.ne']
  field_simp
  linarith only [congrArg (fun x => x*τ^2) h]

lemma exact_identity (hτ : 0 ≤ τ) :
    D.den t τ * (cost (D.varied t τ) (D.probe t τ) - cost D.P D.z) =
      τ^2 * ∑ i, D.w i*D.c i t*((1-D.w i)*D.c i t-(1-D.P t t))/(1+τ*D.c i t) := by
  have h (i : κ) : D.b i t*D.c i t = D.w i^2 * D.c i t^2 := by
    by_cases hn : D.z i t = 0
    · simp [c,hn]
    rw [b,D.support i t hn,c]
    ring
  rw [D.old_cost,cost,← sum_sub_distrib,mul_sum]
  simp only [D.varied_energy t τ hτ,eta,den,
    fun i => scalar_cost (D.w i) (1-D.P t t) (D.b i t) (D.c i t) τ hτ (sq_nonneg _) (D.diag_nn t) (h i)]
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib]
  have he : ∑ i, D.b i t = ∑ i, D.w i*D.c i t := D.balance t
  rw [he,sub_self,mul_zero,zero_add]

lemma strict_decrease (hτ : 0 < τ) (i : κ) (hi : 0 < D.c i t)
    (hr : (1-D.w i)*D.c i t < 1-D.P t t) :
    cost (D.varied t τ) (D.probe t τ) < cost D.P D.z := by
  apply sub_neg.mp
  apply neg_of_mul_neg_right _ (D.den_pos t τ hτ.le).le
  rw [D.exact_identity t τ hτ.le]
  apply mul_neg_of_pos_of_neg (sq_pos_of_pos hτ)
  apply sum_neg' _ ⟨i,mem_univ i,?_⟩
  · intro j _
    have hc : 0 ≤ D.c j t := sq_nonneg _
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (D.pos j).le hc)
      (sub_nonpos.mpr (D.residual j t))
  · exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos (D.pos i) hi) (sub_neg.mpr hr)) (by positivity)


lemma initial : D.varied t 0 = D.P ∧ D.probe t 0 = D.z := by
  constructor
  · ext j k
    simp [varied,raw,eta,scale]
  ext i j
  simp [probe,g,scale]

lemma continuous_varied : ContinuousAt (D.varied t) 0 := by
  have hs (j : ι) : ContinuousAt (fun u => scale t u j) 0 := by
    unfold scale
    split <;> fun_prop
  have he : ContinuousAt (D.eta t) 0 := by
    unfold eta den
    fun_prop (disch := norm_num)
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  change ContinuousAt (fun u => (D.P i j + D.eta t u * D.P t i * D.P t j) /
    (scale t u i * scale t u j)) 0
  apply ContinuousAt.div
  · fun_prop
  · exact (hs i).mul (hs j)
  · exact (mul_pos (scale_pos t 0 le_rfl i) (scale_pos t 0 le_rfl j)).ne'

lemma continuous_probe : ContinuousAt (D.probe t) 0 := by
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  unfold probe scale g
  split <;> fun_prop (disch := norm_num)

/-- For a suitable coordinate, every positive dilation preserves all
probe norms, their supports, and the projection rank, and strictly
lowers the total projected squared norm. -/
theorem descent :
    ∃ t, ContinuousAt (D.varied t) 0 ∧ ContinuousAt (D.probe t) 0 ∧
      D.varied t 0 = D.P ∧ D.probe t 0 = D.z ∧
      ∀ τ : ℝ, 0 < τ →
        (D.varied t τ).IsSymm ∧ D.varied t τ * D.varied t τ = D.varied t τ ∧
        (D.varied t τ).trace = D.P.trace ∧
        (∀ i j, D.probe t τ i j = 0 ↔ D.z i j = 0) ∧
        (∀ i, D.probe t τ i ⬝ᵥ D.probe t τ i = 1) ∧
        cost (D.varied t τ) (D.probe t τ) < cost D.P D.z := by
  obtain ⟨j,i,hi,hr⟩ := D.strict_residual
  exact ⟨j,D.continuous_varied j,D.continuous_probe j,(D.initial j).1,(D.initial j).2,
    fun u hu => ⟨by ext a b; exact D.varied_symm j u b a,D.varied_idem j u hu.le,
      D.varied_trace j u hu.le,D.probe_support j u hu.le,D.probe_unit j u hu.le,
      D.strict_decrease j u hu i hi hr⟩⟩

#print axioms descent

end Data
end RA18.Curvature

module
public import RA18.Spectral
@[expose] public section

/-! An exchange bound from a positive singular vector and the leverage
scores of a rectangular array of coordinate differences. -/
open Matrix Finset Module
noncomputable section
namespace RA18.Exchange

variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma leverage_step {a b c d t p : ℝ} (hc : 0 < c) (hd : 0 ≤ d) (hp : 0 ≤ p) (hb : b ^ 2 ≤ p * d) :
    (b + t*a)^2 ≤ (p + a^2/c) * (d+t^2*c) := by
  apply le_of_mul_le_mul_left _ hc
  field_simp
  rcases hd.eq_or_lt with hd|hd
  · subst d
    have he : b = 0 := by nlinarith only [hb,sq_nonneg b]
    rw [he]
    nlinarith only [mul_nonneg (sq_nonneg (t*c)) hp]
  apply le_of_mul_le_mul_left _ hd
  have h := mul_le_mul_of_nonneg_right hb (show 0 ≤ c*d + t^2*c^2 by positivity)
  nlinarith only [h,sq_nonneg (a*d - t*c*b)]

/-- The coordinatewise fractions of the energy of a subspace
are bounded by nonnegative numbers summing to at most its dimension. -/
lemma leverage (E : Submodule ℝ (ι → ℝ)) :
    ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) ≤ finrank ℝ E ∧
    ∀ x ∈ E, ∀ i, (x i)^2 ≤ p i * (x ⬝ᵥ x) := by
  classical
  induction h : finrank ℝ E using Nat.strong_induction_on generalizing E with
  | ind d ih =>
    by_cases h0 : ∀ x ∈ E, x = 0
    · refine ⟨0,fun _ => le_rfl, by simp, ?_⟩
      intro x hx i
      simp [h0 x hx]
    push Not at h0
    obtain ⟨v,hv,hv0⟩ := h0
    have hp := self_pos hv0
    let ev : (ι → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x => v ⬝ᵥ x
        map_add' := fun x y => dotProduct_add v x y
        map_smul' := fun c x => dotProduct_smul c v x }
    let F := E ⊓ LinearMap.ker ev
    have hl : finrank ℝ F < d := by
      rw [← h]
      exact Submodule.finrank_lt_finrank_of_lt
        ⟨inf_le_left,fun hle => hp.ne' (hle hv).2⟩
    obtain ⟨p,hn,hs,ht⟩ := ih _ hl F rfl
    refine ⟨fun i => p i+(v i)^2/(v ⬝ᵥ v),fun i =>
      add_nonneg (hn i) (div_nonneg (sq_nonneg _) hp.le),?_,?_⟩
    · rw [sum_add_distrib,← sum_div,show (∑ i, (v i)^2) = v ⬝ᵥ v by simp [dotProduct,sq],
        div_self hp.ne']
      apply (add_le_add_left hs 1).trans
      exact_mod_cast hl
    intro x hx i
    let t := (v ⬝ᵥ x)/(v ⬝ᵥ v)
    let z := x - t • v
    have ho : v ⬝ᵥ z = 0 := by
      unfold z t
      rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ hp.ne',sub_self]
    have hz : z ∈ F := ⟨E.sub_mem hx (E.smul_mem _ hv),ho⟩
    have e : x = z + t • v := (sub_add_cancel x (t • v)).symm
    rw [e,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_dotProduct,dotProduct_add,
      dotProduct_add,dotProduct_smul,smul_dotProduct,smul_dotProduct,dotProduct_smul,
      dotProduct_comm z v,ho]
    simp only [smul_eq_mul,mul_zero,add_zero,zero_add,← mul_assoc,← sq]
    exact leverage_step hp (self_nn z) (hn i) (ht z hz i)

/-- Connectedness of the nonzero entries, expressed using constancy
of functions along the edges of the bipartite graph. -/
def Joined (T : Matrix κ ι ℝ) : Prop :=
  ∀ f : ι → ℝ, ∀ g : κ → ℝ, (∀ i j, T j i ≠ 0 → f i = g j) →
    ∃ t : ℝ, (∀ i, f i = t) ∧ (∀ j, g j = t)

structure Contact (T : Matrix κ ι ℝ) (c : ℝ) where
  a : ι → ℝ
  b : κ → ℝ
  ha : ∀ i, 0 < a i
  hb : ∀ j, 0 < b j
  right : T *ᵥ a = b
  left : Tᵀ *ᵥ b = c • a

namespace Contact
variable {T : Matrix κ ι ℝ} {c : ℝ} (s : Contact T c)

def weight (i : ι) (j : κ) := T j i * s.a i * s.b j

lemma weight_nn (ht : ∀ j i, 0 ≤ T j i) (i : ι) (j : κ) : 0 ≤ s.weight i j :=
  mul_nonneg (mul_nonneg (ht _ _) (s.ha i).le) (s.hb j).le

lemma row_mass (i : ι) : ∑ j, s.weight i j = c * (s.a i)^2 := by
  have h : ∑ j, T j i * s.b j = c * s.a i := congrFun s.left i
  simp only [weight,mul_right_comm (T _ _) (s.a i) (s.b _)]
  rw [← sum_mul,h,mul_assoc,sq]

lemma col_mass (j : κ) : ∑ i, s.weight i j = (s.b j)^2 := by
  have h : ∑ i, T j i * s.a i = s.b j := congrFun s.right j
  unfold weight
  rw [← sum_mul,h,sq]

def diff : (ι → ℝ) →ₗ[ℝ] (ι × κ → ℝ) where
  toFun y p := Real.sqrt (s.weight p.1 p.2) *
    (y p.1 / s.a p.1 - (T *ᵥ y) p.2 / s.b p.2)
  map_add' := by intros; ext; simp [mulVec_add,add_div]; ring
  map_smul' := by intros; ext; simp [mulVec_smul]; ring

lemma diff_eq (y : ι → ℝ) (i : ι) (j : κ) :
    s.diff y (i,j) = Real.sqrt (s.weight i j) * (y i / s.a i - (T *ᵥ y) j / s.b j) :=
  rfl

lemma diff_rank [Nonempty ι] :
    finrank ℝ s.diff.range + 1 ≤ Fintype.card ι := by
  have he : s.diff s.a = 0 := by
    ext ⟨i,j⟩
    rw [s.diff_eq,s.right,div_self (s.ha i).ne',div_self (s.hb j).ne',sub_self,mul_zero]
    rfl
  have hn : s.a ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact fun h => (s.ha i).ne' (congrFun h i)
  have hk : 0 < finrank ℝ s.diff.ker := finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨s.a,LinearMap.mem_ker.mpr he⟩,fun h => hn (congrArg Subtype.val h)⟩
  have h := s.diff.finrank_range_add_finrank_ker
  rw [finrank_pi] at h
  omega

lemma norm (ht : ∀ j i, 0 ≤ T j i) (y : ι → ℝ) :
    s.diff y ⬝ᵥ s.diff y = c * (y ⬝ᵥ y) - (T *ᵥ y) ⬝ᵥ (T *ᵥ y) := by
  let f := fun i => y i / s.a i
  let g := fun j => (T *ᵥ y) j / s.b j
  have aa (i : ι) : (∑ j, s.weight i j * f i ^ 2) = c * (y i * y i) := by
    rw [← sum_mul,s.row_mass]
    unfold f
    field_simp [(s.ha i).ne']
  have bb (j : κ) : (∑ i, s.weight i j * g j ^ 2) = (T *ᵥ y) j * (T *ᵥ y) j := by
    rw [← sum_mul,s.col_mass]
    unfold g
    field_simp [(s.hb j).ne']
  have ab (j : κ) : (∑ i, s.weight i j * f i * g j) = (T *ᵥ y) j * (T *ᵥ y) j := by
    have h (i : ι) : s.weight i j * f i * g j = (T j i * y i) * (T *ᵥ y) j := by
      unfold f g weight
      field_simp [(s.ha i).ne',(s.hb j).ne']
    simp_rw [h]
    rw [← sum_mul]
    rfl
  unfold dotProduct
  rw [Fintype.sum_prod_type]
  have h (i : ι) (j : κ) : s.diff y (i,j) * s.diff y (i,j) =
      s.weight i j * f i ^ 2 + s.weight i j * g j ^ 2 - 2 * (s.weight i j * f i * g j) := by
    rw [← sq,s.diff_eq,mul_pow,Real.sq_sqrt (s.weight_nn ht i j)]
    unfold f g
    ring
  simp_rw [h]
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,aa]
  rw [sum_comm (f := fun i j => s.weight i j * g j ^ 2),
    sum_comm (f := fun i j => s.weight i j * f i * g j)]
  simp_rw [ab,bb]
  unfold mulVec dotProduct
  ring

/-- The coefficient sum on the left side of the exchange inequality. -/
lemma coefficients :
    (∑ i, ∑ j, s.weight i j * ((s.a i ^ 2)⁻¹ - (s.b j ^ 2)⁻¹)) =
      (Fintype.card ι : ℝ) * c - Fintype.card κ := by
  simp only [mul_sub,sum_sub_distrib]
  rw [sum_comm (f := fun i j => s.weight i j * (s.b j ^ 2)⁻¹)]
  have ha (i : ι) : ∑ j, s.weight i j * (s.a i ^ 2)⁻¹ = c := by
    rw [← sum_mul,s.row_mass,mul_assoc,mul_inv_cancel₀ (by have := s.ha i; positivity),mul_one]
  have hb (j : κ) : ∑ i, s.weight i j * (s.b j ^ 2)⁻¹ = 1 := by
    rw [← sum_mul,s.col_mass,mul_inv_cancel₀ (by have := s.hb j; positivity)]
  simp_rw [ha,hb]
  simp

lemma zero_case (ht : ∀ j i, 0 ≤ T j i) (hj : Joined T) (y : ι → ℝ) (hy : y ≠ 0)
    (hz : s.diff y = 0) (i : ι) (j : κ) (hle : (T *ᵥ y) j ^ 2 ≤ y i ^ 2) :
    (s.a i ^ 2)⁻¹ - (s.b j ^ 2)⁻¹ ≤ 0 := by
  obtain ⟨t,hf,hg⟩ := hj (fun k => y k / s.a k) (fun l => (T *ᵥ y) l / s.b l)
    (fun k l hkl => by
      have h := congrFun hz (k,l)
      rw [s.diff_eq] at h
      have hp : 0 < s.weight k l :=
        mul_pos (mul_pos (lt_of_le_of_ne (ht _ _) (Ne.symm hkl)) (s.ha k)) (s.hb l)
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (Real.sqrt_pos.mpr hp).ne'))
  have hn : t ≠ 0 := by
    intro e
    apply hy
    ext k
    simpa [e] using (div_eq_iff (s.ha k).ne').mp (hf k)
  rw [(div_eq_iff (s.ha i).ne').mp (hf i),(div_eq_iff (s.hb j).ne').mp (hg j),
    mul_pow,mul_pow] at hle
  apply sub_nonpos.mpr
  simpa using one_div_le_one_div_of_le (sq_pos_of_ne_zero (s.hb j).ne')
    (le_of_mul_le_mul_left hle (sq_pos_of_ne_zero hn))

lemma scalar {a b p q : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ((a ^ 2)⁻¹ - (b ^ 2)⁻¹) * (p^2-q^2) ≤ (p/a-q/b)^2 := by
  field_simp
  nlinarith only [sq_nonneg (a*p-b*q)]

lemma edge_bound (ht : ∀ j i, 0 ≤ T j i) (hj : Joined T) (hc : 0 ≤ c)
    (i : ι) (j : κ) (y : ι → ℝ) (hy : y ≠ 0)
    (hex : (1+c) * (y ⬝ᵥ y - y i ^ 2 + (T *ᵥ y) j ^ 2) ≤
      y ⬝ᵥ y + (T *ᵥ y) ⬝ᵥ (T *ᵥ y))
    (p : ℝ) (hp : 0 ≤ p)
    (hlev : (s.diff y (i,j))^2 ≤ p * (s.diff y ⬝ᵥ s.diff y)) :
    s.weight i j * ((s.a i ^ 2)⁻¹ - (s.b j ^ 2)⁻¹) ≤ (1+c) * p := by
  have h1 : 0 < 1+c := by positivity
  have hw := s.weight_nn ht i j
  have he : s.diff y ⬝ᵥ s.diff y ≤ (1+c) * (y i ^ 2 - (T *ᵥ y) j ^ 2) := by
    rw [s.norm ht]
    linarith only [hex]
  by_cases hn : s.diff y = 0
  · have hh : (T *ᵥ y) j ^ 2 ≤ y i ^ 2 := by
      rw [hn,zero_dotProduct] at he
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right he h1)
    exact (mul_nonpos_of_nonneg_of_nonpos hw (s.zero_case ht hj y hy hn i j hh)).trans
      (mul_nonneg h1.le hp)
  rcases le_total ((s.a i ^ 2)⁻¹ - (s.b j ^ 2)⁻¹) 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos hw h).trans (mul_nonneg h1.le hp)
  rw [s.diff_eq,mul_pow,Real.sq_sqrt hw] at hlev
  have hs := scalar (p := y i) (q := (T *ᵥ y) j) (s.ha i) (s.hb j)
  apply le_of_mul_le_mul_right _ (self_pos hn)
  have hu := mul_le_mul_of_nonneg_left he (mul_nonneg hw h)
  have hv := mul_le_mul_of_nonneg_left hs (mul_nonneg h1.le hw)
  have hz := mul_le_mul_of_nonneg_left hlev h1.le
  linarith only [hu,hv,hz]

include s in
theorem estimate [Nonempty ι] (ht : ∀ j i, 0 ≤ T j i) (hj : Joined T) (hc : 0 ≤ c)
    (hex : ∀ i j, ∃ y : ι → ℝ, y ≠ 0 ∧
      (1+c) * (y ⬝ᵥ y - y i ^ 2 + (T *ᵥ y) j ^ 2) ≤
        y ⬝ᵥ y + (T *ᵥ y) ⬝ᵥ (T *ᵥ y)) :
    1+c ≤ (Fintype.card ι : ℝ) + Fintype.card κ := by
  obtain ⟨p,hp,hs,hlev⟩ := leverage s.diff.range
  have he (i : ι) (j : κ) :
      s.weight i j * ((s.a i ^ 2)⁻¹ - (s.b j ^ 2)⁻¹) ≤ (1+c) * p (i,j) := by
    obtain ⟨y,hy,hy'⟩ := hex i j
    exact s.edge_bound ht hj hc i j y hy hy' _ (hp _) (hlev _ ⟨y,rfl⟩ _)
  have hh := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => he i j
  rw [s.coefficients,← Fintype.sum_prod_type (fun t => (1+c) * p t),← mul_sum] at hh
  have hdim : (finrank ℝ s.diff.range : ℝ) + 1 ≤ Fintype.card ι := by
    exact_mod_cast s.diff_rank
  have hd := mul_le_mul_of_nonneg_left (hs.trans (le_sub_iff_add_le.mpr hdim))
    (show 0 ≤ 1+c by positivity)
  linarith only [hh,hd]

end Contact

open Metric in
/-- Existence of a maximizer uses compactness of a finite dimensional sphere. -/
lemma maximizer [Nonempty ι] (T : Matrix κ ι ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ (∀ y, (T *ᵥ y) ⬝ᵥ (T *ᵥ y) ≤ c * (y ⬝ᵥ y)) ∧
      ∃ x : ι → ℝ, x ≠ 0 ∧ (T *ᵥ x) ⬝ᵥ (T *ᵥ x) = c * (x ⬝ᵥ x) := by
  let S := sphere (0 : ι → ℝ) 1
  let f := fun x => (T *ᵥ x) ⬝ᵥ (T *ᵥ x) / (x ⬝ᵥ x)
  have hx0 (x) (hx : x ∈ S) : x ≠ 0 := by
    intro e
    simp [e,S] at hx
  have hf : ContinuousOn f S := by
    unfold f mulVec dotProduct
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun x hx => (self_pos (hx0 x hx)).ne')
  obtain ⟨x,hx,h⟩ := (isCompact_sphere (0 : ι → ℝ) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr (by norm_num)) hf
  refine ⟨f x,div_nonneg (self_nn _) (self_nn _),?_,x,hx0 x hx,?_⟩
  · intro y
    by_cases hy : y = 0
    · simp [hy]
    have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hu : ‖y‖⁻¹ • y ∈ S := by
      rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
        inv_mul_cancel₀ hn.ne']
    have H := (div_le_iff₀ (self_pos (hx0 _ hu))).mp (h hu)
    simp only [mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul] at H
    apply le_of_mul_le_mul_left _ (inv_pos.mpr hn)
    apply le_of_mul_le_mul_left _ (inv_pos.mpr hn)
    linarith only [H]
  · exact (div_mul_cancel₀ _ (self_pos (hx0 x hx)).ne').symm

lemma maximizer_eigen {T : Matrix κ ι ℝ} {c : ℝ}
    (hm : ∀ y, (T *ᵥ y) ⬝ᵥ (T *ᵥ y) ≤ c * (y ⬝ᵥ y)) {x : ι → ℝ}
    (he : (T *ᵥ x) ⬝ᵥ (T *ᵥ x) = c * (x ⬝ᵥ x)) :
    Tᵀ *ᵥ (T *ᵥ x) = c • x := by
  let y := Tᵀ *ᵥ (T *ᵥ x)
  have h (z) : y ⬝ᵥ z = (T *ᵥ x) ⬝ᵥ (T *ᵥ z) := by
    unfold y
    rw [mulVec_transpose,dotProduct_mulVec]
  have hs : ((T *ᵥ x) ⬝ᵥ (T *ᵥ y))^2 ≤
      ((T *ᵥ x) ⬝ᵥ (T *ᵥ x)) * ((T *ᵥ y) ⬝ᵥ (T *ᵥ y)) := by
    simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ (T *ᵥ x) (T *ᵥ y)
  replace hs := hs.trans (mul_le_mul_of_nonneg_left (hm _) (self_nn _))
  rw [← h y,he] at hs
  have hh : y ⬝ᵥ y ≤ c * (c * (x ⬝ᵥ x)) := by
    rcases (self_nn y).eq_or_lt with hz|hz
    · rw [← hz,← mul_assoc]
      exact mul_nonneg (mul_self_nonneg _) (self_nn _)
    apply le_of_mul_le_mul_right _ hz
    linarith only [hs]
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  change (y-c • x) ⬝ᵥ (y-c • x) = 0
  refine le_antisymm ?_ (self_nn _)
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    dotProduct_comm x y,smul_eq_mul]
  rw [(h x).trans he]
  linarith only [hh]

lemma positive_contact [Nonempty ι] {T : Matrix κ ι ℝ} {c : ℝ}
    (ht : ∀ j i, 0 ≤ T j i) (hj : Joined T)
    (hm : ∀ y, (T *ᵥ y) ⬝ᵥ (T *ᵥ y) ≤ c * (y ⬝ᵥ y)) {x : ι → ℝ} (hx : x ≠ 0)
    (he : (T *ᵥ x) ⬝ᵥ (T *ᵥ x) = c * (x ⬝ᵥ x)) :
    Nonempty (Contact T c) := by
  classical
  let a := fun i => |x i|
  let b := T *ᵥ a
  have ha (i) : 0 ≤ a i := abs_nonneg _
  have hle (j) : |(T *ᵥ x) j| ≤ b j := by
    unfold b a mulVec dotProduct
    simpa only [abs_mul, abs_of_nonneg (ht _ _)] using
      abs_sum_le_sum_abs (fun i => T j i * x i) univ
  have hb (j) := (abs_nonneg _).trans (hle j)
  have he' : b ⬝ᵥ b = c * (a ⬝ᵥ a) := by
    refine le_antisymm (hm _) ?_
    have e : a ⬝ᵥ a = x ⬝ᵥ x := by simp [a,dotProduct,← sq]
    rw [e,← he]
    refine sum_le_sum fun j _ => ?_
    simpa [← sq] using mul_self_le_mul_self (abs_nonneg _) (hle j)
  have hev : Tᵀ *ᵥ b = c • a := maximizer_eigen hm he'
  have eq (i) (j) (h : T j i ≠ 0) : a i = 0 ↔ b j = 0 := by
    have hp : 0 < T j i := lt_of_le_of_ne (ht _ _) h.symm
    have hu : T j i * b j ≤ c * a i := by
      change _ ≤ (c • a) i
      rw [← hev]
      exact single_le_sum (f := fun l => T l i * b l)
        (fun l _ => mul_nonneg (ht _ _) (hb _)) (mem_univ j)
    have hv : T j i * a i ≤ b j :=
      single_le_sum (f := fun k => T j k * a k)
        (fun k _ => mul_nonneg (ht _ _) (ha _)) (mem_univ i)
    constructor
    · intro hi
      rw [hi,mul_zero] at hu
      exact le_antisymm (nonpos_of_mul_nonpos_right hu hp) (hb _)
    · intro hi
      rw [hi] at hv
      exact le_antisymm (nonpos_of_mul_nonpos_right hv hp) (ha _)
  obtain ⟨t,hf,hg⟩ := hj (fun i => if a i = 0 then 0 else 1)
    (fun j => if b j = 0 then 0 else 1) (fun i j h => by simp only [eq i j h])
  have ht0 : t ≠ 0 := by
    intro e
    apply hx
    ext i
    simpa [a,e] using hf i
  refine ⟨a,b,fun i => lt_of_le_of_ne (ha _) ?_,fun j => lt_of_le_of_ne (hb _) ?_,rfl,hev⟩
  · intro e
    exact ht0 (by simpa [← e] using (hf i).symm)
  · intro e
    exact ht0 (by simpa [← e] using (hg j).symm)

variable {r : ℕ}
def initial (E : Fin r ⊕ κ ≃ ι) : Fin r ↪ ι :=
  ⟨fun i => E (Sum.inl i),fun _ _ h => Sum.inl.inj (E.injective h)⟩

open Classical in
def replace (E : Fin r ⊕ κ ≃ ι) (i : Fin r) (j : κ) : Fin r ↪ ι :=
  (initial E).trans (Equiv.swap (E (Sum.inl i)) (E (Sum.inr j))).toEmbedding

def output (U : Frame ι r) (e : Fin r ↪ ι) (x : Fin r → ℝ) :=
  (rows U e *ᵥ x) ⬝ᵥ (rows U e *ᵥ x)

omit [Fintype ι] [Fintype κ] in
lemma replace_output (U : Frame ι r) (E : Fin r ⊕ κ ≃ ι) (i : Fin r) (j : κ)
    (x : Fin r → ℝ) :
    output U (replace E i j) x =
    output U (initial E) x - (U *ᵥ x) (E (Sum.inl i)) ^ 2 + (U *ᵥ x) (E (Sum.inr j)) ^ 2 := by
  classical
  change (∑ k, (U *ᵥ x) (replace E i j k) * (U *ᵥ x) (replace E i j k)) =
    (∑ k, (U *ᵥ x) (initial E k) * (U *ᵥ x) (initial E k)) - _ + _
  have he (k) (hk : k ∈ univ.erase i) : replace E i j k = initial E k := by
    have hki : k ≠ i := (mem_erase.mp hk).1
    have h₁ : initial E k ≠ E (Sum.inl i) := by
      change E (Sum.inl k) ≠ _
      simp [hki]
    have h₂ : initial E k ≠ E (Sum.inr j) := by
      change E (Sum.inl k) ≠ _
      simp
    exact Equiv.swap_apply_of_ne_of_ne h₁ h₂
  have hi : replace E i j i = E (Sum.inr j) := Equiv.swap_apply_left _ _
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ (fun k =>
    (U *ᵥ x) (initial E k) * (U *ᵥ x) (initial E k)) (mem_univ i)]
  rw [hi,show initial E i = E (Sum.inl i) from rfl,← sq,← sq,add_sub_cancel_right]
  congr 1
  exact sum_congr rfl fun k hk => by rw [he k hk]

/-- The squared least singular value of the chosen rows dominates
that of every selection differing in a single row. -/
def LocalBest (U : Frame ι r) (E : Fin r ⊕ κ ≃ ι) : Prop :=
  ∀ i j (x : Fin r → ℝ), x ≠ 0 → ∃ y : Fin r → ℝ, y ≠ 0 ∧
    output U (replace E i j) y * (x ⬝ᵥ x) ≤ output U (initial E) x * (y ⬝ᵥ y)

def signed (U : Frame ι r) (e : Fin r ↪ ι) (d : Fin r → ℝ) : Frame (Fin r) r :=
  Matrix.of fun i j => d i * U (e i) j

omit [Fintype ι] in
lemma signed_eval (U : Frame ι r) (e : Fin r ↪ ι) (d x : Fin r → ℝ) (i : Fin r) :
    (signed U e d *ᵥ x) i = d i * (U *ᵥ x) (e i) := by
  simp [signed,mulVec,dotProduct,mul_assoc,mul_sum]

structure Compatible (U : Frame ι r) (E : Fin r ⊕ κ ≃ ι)
    (T : Matrix κ (Fin r) ℝ) where
  d : Fin r → ℝ
  f : κ → ℝ
  hd : ∀ i, (d i)^2 = 1
  hf : ∀ j, (f j)^2 = 1
  chart : ∀ x j, (T *ᵥ (signed U (initial E) d *ᵥ x)) j = f j * (U *ᵥ x) (E (Sum.inr j))

namespace Compatible
variable {U : Frame ι r} {E : Fin r ⊕ κ ≃ ι} {T : Matrix κ (Fin r) ℝ}
  (s : Compatible U E T)

def B := signed U (initial E) s.d

omit [Fintype ι] [Fintype κ] in
lemma first (x) (i) :
    (s.B *ᵥ x) i ^ 2 = (U *ᵥ x) (E (Sum.inl i)) ^ 2 := by
  unfold B
  rw [signed_eval,mul_pow,s.hd,one_mul]
  rfl

omit [Fintype ι] [Fintype κ] in
lemma second (x) (j) :
    (T *ᵥ (s.B *ᵥ x)) j ^ 2 = (U *ᵥ x) (E (Sum.inr j)) ^ 2 := by
  unfold B
  rw [s.chart,mul_pow,s.hf,one_mul]

omit [Fintype ι] [Fintype κ] in
lemma selected (x) : output U (initial E) x = (s.B *ᵥ x) ⬝ᵥ (s.B *ᵥ x) := by
  simp only [dotProduct,← sq,s.first]
  simp [output,dotProduct,← sq]
  rfl

lemma split (ho : ortho U) (x) :
    x ⬝ᵥ x = (s.B *ᵥ x) ⬝ᵥ (s.B *ᵥ x) +
      (T *ᵥ (s.B *ᵥ x)) ⬝ᵥ (T *ᵥ (s.B *ᵥ x)) := by
  rw [← norm_eq ho]
  simp only [dotProduct,← sq,s.first,s.second]
  rw [← E.sum_comp (fun i => (U *ᵥ x) i ^ 2),Fintype.sum_sum_type]

lemma full_B (ho : ortho U) : full s.B := by
  intro x y h
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  rw [s.split ho,mulVec_sub,h,sub_self,mulVec_zero,zero_dotProduct,zero_dotProduct,add_zero]

end Compatible

/-- For connected nonnegative interpolation coefficients after row sign
changes, a one-exchange local maximizer satisfies the original GTZ bound. -/
theorem connected [Nonempty (Fin r)] (U : Frame ι r) (ho : ortho U)
    (E : Fin r ⊕ κ ≃ ι) (T : Matrix κ (Fin r) ℝ)
    (ht : ∀ j i, 0 ≤ T j i) (hj : Joined T)
    (s : Compatible U E T) (hbest : LocalBest U E) :
    inverseBound (Fintype.card ι) (rows U (initial E)) := by
  obtain ⟨c,hc,hm,v,hv,hv'⟩ := maximizer T
  obtain ⟨q⟩ := positive_contact ht hj hm hv hv'
  have hf := s.full_B ho
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := s.B.mulVecLin) rfl).mp hf v
  change s.B *ᵥ x = v at hx
  have hx0 : x ≠ 0 := by
    intro h
    rw [h,mulVec_zero] at hx
    exact hv hx.symm
  have hn : x ⬝ᵥ x = (1+c) * output U (initial E) x := by
    rw [s.selected,s.split ho,hx,hv']
    ring
  have hp : 0 < output U (initial E) x := by rw [s.selected,hx]; exact self_pos hv
  have hex (i) (j) : ∃ y : Fin r → ℝ, y ≠ 0 ∧
      (1+c) * (y ⬝ᵥ y - y i ^ 2 + (T *ᵥ y) j ^ 2) ≤
        y ⬝ᵥ y + (T *ᵥ y) ⬝ᵥ (T *ᵥ y) := by
    obtain ⟨z,hz,h⟩ := hbest i j x hx0
    refine ⟨s.B *ᵥ z,fun e => hz (hf (e.trans s.B.mulVec_zero.symm)),?_⟩
    rw [hn,replace_output,s.selected z,← s.first z,← s.second z,s.split ho z] at h
    apply le_of_mul_le_mul_right _ hp
    linarith only [h]
  have hbound : 1+c ≤ Fintype.card ι := by
    have he := Fintype.card_congr E
    rw [Fintype.card_sum] at he
    rw [← he,Nat.cast_add]
    exact q.estimate ht hj hc hex
  apply floor_iff_inverse.mp
  intro y
  change y ⬝ᵥ y ≤ (Fintype.card ι:ℝ) * output U (initial E) y
  rw [s.selected,s.split ho]
  have hu := mul_le_mul_of_nonneg_right hbound (self_nn (s.B *ᵥ y))
  linarith only [hm (s.B *ᵥ y),hu]

#print axioms connected

/-! Simultaneous exchanges in distinct components. -/

def obs (T : Matrix κ ι ℝ) (x : ι → ℝ) : ι ⊕ κ → ℝ :=
  Sum.elim x (T *ᵥ x)

def bill (T : Matrix κ ι ℝ) (e : ι ↪ ι ⊕ κ) (x : ι → ℝ) :=
  ∑ i, (obs T x (e i))^2

def Improve (T : Matrix κ ι ℝ) (c : ℝ) : Prop :=
  ∃ e : ι ↪ ι ⊕ κ, ∀ x : ι → ℝ, x ≠ 0 →
    x ⬝ᵥ x + (T *ᵥ x) ⬝ᵥ (T *ᵥ x) < (1+c) * bill T e x

lemma improve_joined [Nonempty ι] {T : Matrix κ ι ℝ} {c : ℝ}
    (ht : ∀ j i, 0 ≤ T j i) (hj : Joined T) (hc : 0 ≤ c)
    (hm : ∀ x, (T *ᵥ x) ⬝ᵥ (T *ᵥ x) ≤ c * (x ⬝ᵥ x))
    (hs : (Fintype.card ι:ℝ)+Fintype.card κ < 1+c) :
    Improve T c := by
  classical
  unfold Improve
  by_contra! h
  obtain ⟨x,hx,he⟩ := h Function.Embedding.inl
  have hx' : bill T Function.Embedding.inl x = x ⬝ᵥ x :=
    sum_congr rfl fun i _ => sq (x i)
  rw [hx'] at he
  obtain ⟨q⟩ := positive_contact ht hj hm hx
    (show (T *ᵥ x) ⬝ᵥ (T *ᵥ x) = c * (x ⬝ᵥ x) by linarith only [he,hm x])
  apply hs.not_ge
  apply q.estimate ht hj hc
  intro i j
  let e : ι ↪ ι ⊕ κ :=
    Function.Embedding.inl.trans (Equiv.swap (Sum.inl i) (Sum.inr j)).toEmbedding
  obtain ⟨y,hy,hh⟩ := h e
  have heq : bill T e y = y ⬝ᵥ y - y i ^ 2 + (T *ᵥ y) j ^ 2 := by
    have hi : e i = Sum.inr j := Equiv.swap_apply_left _ _
    have hk (k) (hki : k ∈ univ.erase i) : e k = Sum.inl k :=
      Equiv.swap_apply_of_ne_of_ne (fun h => (mem_erase.mp hki).1 (Sum.inl.inj h)) (by simp)
    unfold bill dotProduct
    rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ (fun k => y k * y k) (mem_univ i)]
    rw [hi,← sq,add_sub_cancel_right]
    apply congrArg (· + (T *ᵥ y) j ^ 2)
    exact sum_congr rfl fun k hk' => by rw [hk k hk']; exact sq _
  rw [heq] at hh
  exact ⟨y,hy,hh⟩

section Join
variable (p : ι → Prop) (q : κ → Prop) [DecidablePred p] [DecidablePred q]

def cut (T : Matrix κ ι ℝ) :=
  T.submatrix (Subtype.val : Subtype q → κ) (Subtype.val : Subtype p → ι)

def part (x : ι → ℝ) (i : Subtype p) := x i.val

def block (T : Matrix κ ι ℝ) : Prop := ∀ i j, T j i ≠ 0 → (p i ↔ q j)

omit [Fintype κ] [DecidablePred q] in
lemma cut_eval {T : Matrix κ ι ℝ} (hb : block p q T) (x : ι → ℝ) (j : Subtype q) :
    (cut p q T *ᵥ part p x) j = (T *ᵥ x) j.val := by
  unfold mulVec dotProduct
  rw [← Fintype.sum_subtype_add_sum_subtype p (fun i => T j.val i * x i)]
  rw [sum_eq_zero (s := univ (α := {i // ¬p i})) (fun i _ => by
    have h : T j.val i.val = 0 := by
      by_contra h
      exact i.property ((hb _ _ h).mpr j.property)
    rw [h,zero_mul]),add_zero]
  rfl

lemma part_sq (x : ι → ℝ) :
    part p x ⬝ᵥ part p x + part (fun i => ¬p i) x ⬝ᵥ part (fun i => ¬p i) x = x ⬝ᵥ x :=
  Fintype.sum_subtype_add_sum_subtype p (fun i => x i*x i)

lemma cut_bound {T : Matrix κ ι ℝ} {c : ℝ} (hb : block p q T)
    (hm : ∀ x, (T *ᵥ x) ⬝ᵥ (T *ᵥ x) ≤ c * (x ⬝ᵥ x))
    (y : Subtype p → ℝ) :
    (cut p q T *ᵥ y) ⬝ᵥ (cut p q T *ᵥ y) ≤ c * (y ⬝ᵥ y) := by
  let x := fun i => if hi : p i then y ⟨i,hi⟩ else 0
  have ht : part p x = y := by ext i; simp [part,x,i.property]
  have hz : part (fun i => ¬p i) x = 0 := by ext i; simp [part,x,i.property]
  have hy := hm x
  rw [← part_sq p x,ht,hz,zero_dotProduct,add_zero,← part_sq q (T *ᵥ x)] at hy
  have he : cut p q T *ᵥ y = part q (T *ᵥ x) := by rw [← ht]; exact funext (cut_eval p q hb x)
  rw [he]
  exact le_trans (le_add_of_nonneg_right (self_nn _)) hy

def glue
    (e : Subtype p ↪ Subtype p ⊕ Subtype q)
    (f : {i // ¬p i} ↪ {i // ¬p i} ⊕ {j // ¬q j}) : ι ↪ ι ⊕ κ :=
  ((Equiv.sumCompl p).symm.toEmbedding.trans (e.sumMap f)).trans
    ((Equiv.sumSumSumComm _ _ _ _).trans
      (Equiv.sumCongr (Equiv.sumCompl p) (Equiv.sumCompl q))).toEmbedding

omit [Fintype κ] in
lemma glue_bill {T : Matrix κ ι ℝ} (hb : block p q T)
    (e : Subtype p ↪ Subtype p ⊕ Subtype q)
    (f : {i // ¬p i} ↪ {i // ¬p i} ⊕ {j // ¬q j}) (x : ι → ℝ) :
    bill T (glue p q e f) x =
      bill (cut p q T) e (part p x) +
      bill (cut (fun i => ¬p i) (fun j => ¬q j) T) f (part (fun i => ¬p i) x) := by
  have hb' : block (fun i => ¬p i) (fun j => ¬q j) T := fun i j h => not_congr (hb i j h)
  unfold bill
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    simp only [glue, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Equiv.sumCompl_symm_apply_of_pos i.property]
    rw [show (e.sumMap f) (Sum.inl i) = Sum.inl (e i) from rfl]
    cases h : e i with
    | inl k => rfl
    | inr j => exact congrArg (fun t : ℝ => t^2) (cut_eval p q hb x j).symm
  · refine sum_congr rfl fun i _ => ?_
    simp only [glue,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,
      Equiv.sumCompl_symm_apply_of_neg i.property]
    rw [show (e.sumMap f) (Sum.inr i) = Sum.inr (f i) from rfl]
    cases h : f i with
    | inl k => rfl
    | inr j => exact congrArg (fun t : ℝ => t^2) (cut_eval _ _ hb' x j).symm

lemma weak {T : Matrix κ ι ℝ} {e : ι ↪ ι ⊕ κ} {c : ℝ}
    (h : ∀ x : ι → ℝ, x ≠ 0 →
      x ⬝ᵥ x + (T *ᵥ x) ⬝ᵥ (T *ᵥ x) < (1+c) * bill T e x) (x : ι → ℝ) :
    x ⬝ᵥ x + (T *ᵥ x) ⬝ᵥ (T *ᵥ x) ≤ (1+c) * bill T e x := by
  by_cases hx : x = 0
  · have hz : obs T 0 = 0 := by ext i; cases i <;> simp [obs]
    simp [hx,bill,hz]
  exact (h x hx).le

lemma glue_improve {T : Matrix κ ι ℝ} {c : ℝ} (hb : block p q T)
    (h₁ : Improve (cut p q T) c)
    (h₂ : Improve (cut (fun i => ¬p i) (fun j => ¬q j) T) c) :
    Improve T c := by
  obtain ⟨e,h⟩ := h₁
  obtain ⟨f,g⟩ := h₂
  have hb' : block (fun i => ¬p i) (fun j => ¬q j) T := fun i j h => not_congr (hb i j h)
  refine ⟨glue p q e f,fun x hx => ?_⟩
  have h₁ : part q (T *ᵥ x) = cut p q T *ᵥ part p x := (funext (cut_eval p q hb x)).symm
  have h₂ : part (fun j => ¬q j) (T *ᵥ x) =
      cut (fun i => ¬p i) (fun j => ¬q j) T *ᵥ part (fun i => ¬p i) x :=
    (funext (cut_eval _ _ hb' x)).symm
  rw [glue_bill p q hb,← part_sq p x,← part_sq q (T *ᵥ x),h₁,h₂,add_add_add_comm,mul_add]
  by_cases hy : part p x = 0
  · have hz : part (fun i => ¬p i) x ≠ 0 := by
      intro he
      apply hx
      apply dotProduct_self_eq_zero.mp
      rw [← part_sq p x,hy,he,zero_dotProduct,zero_dotProduct,add_zero]
    exact add_lt_add_of_le_of_lt (weak h _) (g _ hz)
  exact add_lt_add_of_lt_of_le (h _ hy) (weak g _)

end Join

lemma simultaneous {T : Matrix κ ι ℝ} {c : ℝ}
    (ht : ∀ j i, 0 ≤ T j i) (hc : 0 ≤ c)
    (hm : ∀ x, (T *ᵥ x) ⬝ᵥ (T *ᵥ x) ≤ c * (x ⬝ᵥ x))
    (hs : (Fintype.card ι:ℝ)+Fintype.card κ < 1+c) :
    Improve T c := by
  classical
  induction h : Fintype.card ι + Fintype.card κ using Nat.strong_induction_on
      generalizing ι κ with
  | ind d ih =>
    cases isEmpty_or_nonempty ι with
    | inl h0 =>
      exact ⟨Function.Embedding.inl,fun x hx => (hx (Subsingleton.elim x 0)).elim⟩
    | inr h0 =>
      by_cases hj : Joined T
      · exact improve_joined ht hj hc hm hs
      unfold Joined at hj
      push Not at hj
      obtain ⟨f,g,hfg,hn⟩ := hj
      let i₀ : ι := Classical.choice h0
      let p := fun i => f i = f i₀
      let q := fun j => g j = f i₀
      have hb : block p q T := fun i j h => by unfold p q; rw [hfg _ _ h]
      have hb' : block (fun i => ¬p i) (fun j => ¬q j) T := fun i j h => not_congr (hb i j h)
      have hleft : Fintype.card (Subtype p) + Fintype.card (Subtype q) < d := by
        rw [← h]
        by_cases hp : ∀ i, f i = f i₀
        · obtain ⟨j,hj⟩ := hn (f i₀) hp
          exact Nat.add_lt_add_of_le_of_lt (Fintype.card_subtype_le _)
            (Fintype.card_subtype_lt (p := q) hj)
        push Not at hp
        obtain ⟨i,hi⟩ := hp
        exact Nat.add_lt_add_of_lt_of_le (Fintype.card_subtype_lt (p := p) hi)
          (Fintype.card_subtype_le _)
      have hright : Fintype.card {i // ¬p i} + Fintype.card {j // ¬q j} < d := by
        rw [← h]
        exact Nat.add_lt_add_of_lt_of_le
          (Fintype.card_subtype_lt (p := fun i => ¬p i) (x := i₀) (fun h => h rfl))
          (Fintype.card_subtype_le _)
      have small {u v : ℕ} (hu : u + v < d) : (u:ℝ)+(v:ℝ) < 1+c := by
        apply lt_trans _ hs
        exact_mod_cast hu.trans_eq h.symm
      apply glue_improve p q hb
      · exact ih _ hleft (fun j i => ht _ _) (cut_bound p q hb hm) (small hleft) rfl
      · exact ih _ hright (fun j i => ht _ _) (cut_bound _ _ hb' hm) (small hright) rfl

/-- The chosen rows maximize the least singular value over all selections.
The Rayleigh quotient formulation also compares against singular matrices. -/
def Best (U : Frame ι r) (E : Fin r ⊕ κ ≃ ι) : Prop :=
  ∀ (e : Fin r ↪ ι) (x : Fin r → ℝ), x ≠ 0 → ∃ y : Fin r → ℝ, y ≠ 0 ∧
    output U e y * (x ⬝ᵥ x) ≤ output U (initial E) x * (y ⬝ᵥ y)

omit [Fintype ι] [Fintype κ] in
lemma Compatible.bill_eq {U : Frame ι r} {E : Fin r ⊕ κ ≃ ι} {T : Matrix κ (Fin r) ℝ}
    (s : Compatible U E T) (e : Fin r ↪ Fin r ⊕ κ) (x : Fin r → ℝ) :
    bill T e (s.B *ᵥ x) = output U (e.trans E.toEmbedding) x := by
  change (∑ i, (obs T (s.B *ᵥ x) (e i))^2) =
    ∑ i, (U *ᵥ x) (E (e i)) * (U *ᵥ x) (E (e i))
  refine sum_congr rfl fun i _ => ?_
  rw [← sq]
  cases e i with
  | inl k => exact s.first x k
  | inr j => exact s.second x j

/-- No real counterexample can have a globally optimal basis
whose interpolation matrix is nonnegative after row and column sign changes.
The support graph can be disconnected. -/
theorem signable (U : Frame ι r) (ho : ortho U)
    (E : Fin r ⊕ κ ≃ ι) (T : Matrix κ (Fin r) ℝ)
    (ht : ∀ j i, 0 ≤ T j i) (s : Compatible U E T) (hbest : Best U E) :
    inverseBound (Fintype.card ι) (rows U (initial E)) := by
  apply floor_iff_inverse.mp
  cases isEmpty_or_nonempty (Fin r) with
  | inl h0 =>
    intro x
    rw [show x = 0 by exact Subsingleton.elim _ _]
    simp
  | inr h0 =>
    obtain ⟨c,hc,hm,v,hv,hv'⟩ := maximizer T
    have hbound : 1+c ≤ Fintype.card ι := by
      by_contra! h
      have hf := s.full_B ho
      obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := s.B.mulVecLin) rfl).mp hf v
      change s.B *ᵥ x = v at hx
      have hx0 : x ≠ 0 := by
        intro h
        rw [h,mulVec_zero] at hx
        exact hv hx.symm
      have hn : x ⬝ᵥ x = (1+c) * output U (initial E) x := by
        rw [s.selected,s.split ho,hx,hv']
        ring
      have hp : 0 < output U (initial E) x := by rw [s.selected,hx]; exact self_pos hv
      rw [← Fintype.card_congr E,Fintype.card_sum,Nat.cast_add] at h
      obtain ⟨e,he⟩ := simultaneous ht hc hm h
      obtain ⟨y,hy,hh⟩ := hbest (e.trans E.toEmbedding) x hx0
      have hz : s.B *ᵥ y ≠ 0 := fun eq => hy (hf (eq.trans s.B.mulVec_zero.symm))
      specialize he _ hz
      rw [← s.split ho,s.bill_eq] at he
      rw [hn] at hh
      linarith only [hh,mul_lt_mul_of_pos_left he hp]
    intro y
    change y ⬝ᵥ y ≤ (Fintype.card ι:ℝ) * output U (initial E) y
    rw [s.selected,s.split ho]
    have hu := mul_le_mul_of_nonneg_right hbound (self_nn (s.B *ᵥ y))
    linarith only [hm (s.B *ᵥ y),hu]

#print axioms signable
end RA18.Exchange

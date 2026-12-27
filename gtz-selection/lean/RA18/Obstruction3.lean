module
public import RA18.Range3
public import RA18.Spectral
@[expose] public section

/-! Triple determinants, their pair marginals, and the signed triangle inequality. -/
open Finset Matrix
noncomputable section
namespace RA18.Three

def cubic (a b c f g h : ℝ) := (a*b-f^2)*c + 2*f*g*h - a*g^2 - b*h^2

lemma cubic_psd {a b c f g h : ℝ} (ha : 0 < a) (hab : 0 < a*b-f^2)
    (hd : 0 ≤ cubic a b c f g h) (x y z : ℝ) :
    0 ≤ x*(a*x+f*y+h*z)+y*(f*x+b*y+g*z)+z*(h*x+g*y+c*z) := by
  apply nonneg_of_mul_nonneg_right _ (mul_pos ha hab)
  unfold cubic at hd
  linarith only [mul_nonneg hab.le (sq_nonneg (a*x+f*y+h*z)),
    sq_nonneg ((a*b-f^2)*y+(a*g-f*h)*z),
    mul_nonneg ha.le (mul_nonneg hd (sq_nonneg z))]

def Bad (P : Matrix Ix Ix ℝ) (w : Ix → ℝ) :=
  ∀ e : Fin 3 ↪ Ix, ¬ (P.submatrix e e - diagonal (w ∘ e)).PosSemidef

structure Data (P : Matrix Ix Ix ℝ) (w x : Ix → ℝ) : Prop where
  near : Near w x
  sym : ∀ i j, P i j = P j i
  idemp : ∀ i j, ∑ k, P i k * P j k = P i j
  diag : ∀ i, P i i = x i + w i
  bad : Bad P w

variable {P : Matrix Ix Ix ℝ} {w x : Ix → ℝ} {i j k : Ix}

lemma Data.pos (h : Data P w x) (i) : 0 < x i :=
  (by norm_num : (0:ℝ) < 0.349).trans (h.near.bounds i).2.2.1

lemma Data.neg (h : Data P w x) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (hp : 0 < x i*x j-(P i j)^2) :
    cubic (x i) (x j) (x k) (P i j) (P j k) (P k i) < 0 := by
  by_contra! hc
  let e : Fin 3 ↪ Ix := ⟨![i,j,k], by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hij,hjk,hki,hij.symm,hjk.symm,hki.symm]⟩
  apply h.bad e
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · apply IsHermitian.sub
    · ext a b
      simp [h.sym (e a) (e b)]
    ext a b
    by_cases he : a = b <;> simp [he,Ne.symm]
  intro y
  simp only [star_trivial,dotProduct,Fin.sum_univ_three,mulVec]
  simpa [show e 0 = i from rfl,show e 1 = j from rfl,show e 2 = k from rfl,h.diag,h.sym i k,h.sym j i,h.sym k j] using
    cubic_psd (h.pos i) hp hc (y 0) (y 1) (y 2)

def shift (P : Matrix Ix Ix ℝ) (w : Ix → ℝ) (i j : Ix) :=
  P i j - if i = j then w i else 0

lemma Data.square (h : Data P w x) (i j) :
    ∑ k, shift P w i k * shift P w j k =
      (1-w i-w j)*P i j + if i = j then (w i)^2 else 0 := by
  simp only [shift,sub_mul,mul_sub,ite_mul,mul_ite,mul_zero,zero_mul,
    sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,h.idemp]
  rw [h.sym j i]
  by_cases he : i = j
  · subst j
    simp
    ring
  simp [he]
  ring

lemma Data.pair (h : Data P w x) (hij : i ≠ j) :
    0.15*x i*x j ≤ (P i j)^2 := by
  by_cases hp : 0 < x i*x j-(P i j)^2
  · apply h.near.pair_bound hij
    have hi : ∑ k, (shift P w i k)^2 = (1-w i-w i)*x i+w i*(1-w i) := by
      simp only [sq,h.square,ite_true,h.diag]
      ring
    have hj : ∑ k, (shift P w j k)^2 = (1-w j-w j)*x j+w j*(1-w j) := by
      simp only [sq,h.square,ite_true,h.diag]
      ring
    have hf : ∑ k, cubic (x i) (x j) (x k) (P i j)
        (shift P w j k) (shift P w i k) ≤ 0 := by
      refine sum_nonpos fun k _ => ?_
      by_cases hki : k = i
      · subst k
        simp only [cubic,shift,h.diag,ite_eq_right hij.symm,ite_true,h.sym j i]
        exact le_of_eq (by ring)
      by_cases hjk : j = k
      · subst k
        simp only [cubic,shift,h.diag,ite_eq_right hij,ite_true]
        exact le_of_eq (by ring)
      simpa only [shift,ite_eq_right hjk,ite_eq_right (Ne.symm hki),sub_zero,h.sym i k] using
        (h.neg hij hjk hki hp).le
    simp only [cubic,sub_eq_add_neg] at hf
    simp only [sum_add_distrib,sum_neg_distrib] at hf
    have he := h.square j i
    rw [ite_eq_right hij.symm,h.sym j i] at he
    simp only [mul_assoc,← mul_sum,h.near.sumx,hi,hj,he] at hf
    linarith only [hf]
  linarith only [hp,mul_pos (h.pos i) (h.pos j)]



def price (P : Matrix Ix Ix ℝ) (x : Ix → ℝ) (i j : Ix) :=
  (P i j)^2 / (x i*x j)

lemma Data.low (h : Data P w x) (hij : i ≠ j) : 0.15 ≤ price P x i j := by
  rw [price, le_div_iff₀ (mul_pos (h.pos i) (h.pos j)),← mul_assoc]
  exact h.pair hij

lemma product_test {a b c p : ℝ} (ha : 0.15 ≤ a) (hb : 0.15 ≤ b) (hc : 0.15 ≤ c)
    (hp : 0 < p) (he : p^2 = a*b*c) (hs : a+b+c < 1.3) :
    a+b+c < 1+2*p := by
  by_contra! hh
  have h1 : 0.15*(a+b-0.15) ≤ a*b := by nlinarith
  have h2 : 0.15^2*(a+b+c-0.30) ≤ a*b*c := by
    linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ c by linarith),
      mul_nonneg (show 0 ≤ a+b-0.30 by linarith) (sub_nonneg.mpr hc)]
  nlinarith only [h2,he,mul_pos (show 0 < 1.3-(a+b+c) by linarith)
    (show 0 < a+b+c-0.79 by linarith),sq_le_sq₀ (by linarith : 0 ≤ 2*p)
      (by linarith : 0 ≤ a+b+c-1) |>.mpr (by linarith)]

lemma Data.triangle (h : Data P w x) (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (hp : 0 < P i j * P j k * P k i) :
    1.3 ≤ price P x i j + price P x j k + price P x k i := by
  by_contra! hf
  have ha := h.low hij
  have hb := h.low hjk
  have hc := h.low hki
  have hi := h.pos i
  have hj := h.pos j
  have hk := h.pos k
  have hz : price P x i j < 1 := by linarith
  unfold price at hz
  have hn := h.neg hij hjk hki (by
    rw [div_lt_iff₀ (by positivity : 0 < x i*x j)] at hz; linarith)
  have he : (P i j*P j k*P k i / (x i*x j*x k))^2 =
      price P x i j * price P x j k * price P x k i := by
    unfold price
    field_simp
  have ht := product_test ha hb hc (div_pos hp (by positivity)) he hf
  unfold price at ht
  field_simp at ht
  unfold cubic at hn
  linarith only [ht,hn]

lemma Data.rowSum (h : Data P w x) (i) :
    ∑ j ∈ univ.erase i, (P i j)^2 = P i i - (P i i)^2 := by
  rw [sum_erase_eq_sub (mem_univ i)]
  simp only [sq,h.idemp]

lemma Data.abs_off (h : Data P w x) (hij : i ≠ j) :
    0.13 < |P i j| ∧ |P i j| ≤ 0.5 := by
  have he := h.pair hij
  have h₁ := (h.near.bounds i).2.2.1
  have h₂ := (h.near.bounds j).2.2.1
  have hl := mul_lt_mul_of_pos_left h₂ (h.pos i)
  have hu : (P i j)^2 ≤ P i i - (P i i)^2 := by
    rw [← h.rowSum i]
    exact single_le_sum (f := fun l => (P i l)^2) (fun _ _ => sq_nonneg _)
      (mem_erase.mpr ⟨hij.symm,mem_univ _⟩)
  constructor
  · nlinarith only [he,h₁,hl,sq_abs (P i j),abs_nonneg (P i j)]
  · nlinarith only [hu,sq_abs (P i j),sq_nonneg (P i i - 0.5)]

lemma Data.cross (h : Data P w x) (hij : i ≠ j) :
    ∑ k ∈ ({i,j} : Finset Ix)ᶜ, P j k * P k i =
      (1-P i i-P j j)*P i j := by
  rw [← sub_eq_of_eq_add' (sum_add_sum_compl {i,j} (fun k => P j k * P k i)).symm]
  have he : ∑ k, P j k * P k i = P i j := by
    simp_rw [fun k => h.sym k i]
    rw [h.idemp,h.sym j i]
  rw [he,sum_pair hij,h.sym j i]
  ring

lemma Data.cross_bound (h : Data P w x) (hij : i ≠ j) :
    |∑ k ∈ ({i,j} : Finset Ix)ᶜ, P j k * P k i| < 4*0.13^2 := by
  rw [h.cross hij,abs_mul]
  obtain ⟨hi,hi'⟩ := (h.near.bounds i).2.2.2.2
  obtain ⟨hj,hj'⟩ := (h.near.bounds j).2.2.2.2
  have hb : |1-P i i-P j j| ≤ 0.11 := by
    rw [h.diag,h.diag,abs_le]
    constructor <;> linarith
  apply lt_of_le_of_lt (mul_le_mul hb (h.abs_off hij).2 (abs_nonneg _) (by norm_num))
  norm_num

lemma Data.both (h : Data P w x) (hij : i ≠ j) (c : ℝ) (hn : c ≠ 0) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ 0 < c * (P j k * P k i) := by
  by_contra! hf
  let S := ({i,j} : Finset Ix)ᶜ
  have hs : S.card = 4 := by simp [S,card_compl,hij,Ix]
  have h1 (k) (hk : k ∈ S) : c * (P j k * P k i) ≤ -|c| * 0.13^2 := by
    simp only [S,mem_compl,mem_insert,mem_singleton,not_or] at hk
    have hh := hf k hk.1 hk.2
    have hl : 0.13^2 ≤ |P j k| * |P k i| :=
      (sq _).le.trans (mul_le_mul (h.abs_off (Ne.symm hk.2)).1.le
        (h.abs_off hk.1).1.le (by norm_num) (abs_nonneg _))
    have ha := mul_le_mul_of_nonneg_left hl (abs_nonneg c)
    rw [← abs_mul,← abs_mul,abs_of_nonpos hh] at ha
    linarith only [ha]
  have hh := sum_le_sum h1
  rw [← mul_sum,sum_const,hs,nsmul_eq_mul] at hh
  have he := mul_lt_mul_of_pos_left (h.cross_bound hij) (abs_pos.mpr hn)
  rw [← abs_mul] at he
  change |c * ∑ k ∈ S, P j k * P k i| < _ at he
  norm_num at hh
  linarith only [hh,(abs_lt.mp he).1]



lemma Data.signed (h : Data P w x) (hij : i ≠ j) :
    (∃ k, k ≠ i ∧ k ≠ j ∧ 0 < P i j * P j k * P k i) ∧
    (∃ k, k ≠ i ∧ k ≠ j ∧ P i j * P j k * P k i < 0) := by
  have hn := (abs_pos.mp (show 0 < |P i j| by linarith [(h.abs_off hij).1]))
  obtain ⟨k,hk,hl,hp⟩ := h.both hij _ hn
  obtain ⟨l,hl',hm,hn'⟩ := h.both hij _ (neg_ne_zero.mpr hn)
  exact ⟨⟨k,hk,hl,by linarith⟩,⟨l,hl',hm,by linarith⟩⟩

lemma sum_off (f : Ix → Ix → ℝ) (h : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j ∈ univ.erase i, f i j =
      2 * ∑ i, ∑ j ∈ univ.filter (i < ·), f i j := by
  let l := fun i => univ.filter (fun j : Ix => j < i)
  have he (i : Ix) : ∑ j ∈ univ.erase i, f i j =
      (∑ j ∈ univ.filter (i < ·), f i j) + ∑ j ∈ l i, f i j := by
    have eq : univ.erase i = univ.filter (i < ·) ∪ l i := by
      ext j
      simp only [l,mem_erase,mem_union,mem_filter,mem_univ,and_true,true_and]
      rw [ne_iff_lt_or_gt,or_comm]
    rw [eq,sum_union]
    exact disjoint_left.mpr (fun j hj hk => (mem_filter.mp hj).2.not_ge (mem_filter.mp hk).2.le)
  simp_rw [he]
  rw [sum_add_distrib,two_mul]
  congr 1
  simp only [l,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h i j]

lemma price_sym (h : Data P w x) (i j : Ix) : price P x i j = price P x j i := by
  simp only [price,h.sym i j,mul_comm (x i) (x j)]

lemma Data.prices (h : Data P w x) :
    ∑ i, ∑ j ∈ univ.erase i, price P x i j ≤ 45/4 := by
  let f := fun i j => (P i j)^2 / (x i)^2
  have h1 (i j) : 2 * price P x i j ≤ f i j + f j i := by
    have hi := h.pos i
    have hj := h.pos j
    unfold price f
    rw [h.sym j i]
    field_simp
    nlinarith only [mul_nonneg (sq_nonneg (P i j)) (sq_nonneg (x i-x j))]
  have h2 : (∑ i, ∑ j ∈ univ.erase i, f i j) ≤ 45/4 := by
    apply le_trans _ (div_le_div_of_nonneg_right h.near.budget (by norm_num : (0:ℝ) ≤ 4))
    rw [sum_div]
    apply sum_le_sum
    intro i _
    unfold f
    rw [← sum_div,h.rowSum,div_right_comm (1:ℝ)]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (P i i - 0.5)]) (sq_nonneg _)
  have h3 : (∑ i, ∑ j ∈ univ.erase i, f j i) = ∑ i, ∑ j ∈ univ.erase i, f i j := by
    simp only [sum_erase_eq_sub (mem_univ _),sum_sub_distrib]
    rw [sum_comm]
  have hh := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ.erase i) fun j _ => h1 i j
  simp only [← mul_sum,sum_add_distrib] at hh
  linarith only [h2,h3,hh]

end RA18.Three

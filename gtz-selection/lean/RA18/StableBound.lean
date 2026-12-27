module
public import RA18.StableScalar
@[expose] public section
open Matrix Finset
noncomputable section
namespace RA18.Stable
variable {ι : Type} [Fintype ι] {r : ℕ}
local notation "V" => (Fin r → ℝ)

/-- Remove the component on the line spanned by b. -/
def residual (b y : V) := y - ((b ⬝ᵥ y)/(b ⬝ᵥ b)) • b

def length (x : V) := Real.sqrt (x ⬝ᵥ x)

lemma lengths (x : V) : (length x)^2 = x ⬝ᵥ x := Real.sq_sqrt (self_nn x)

lemma perpendicular (b y : V) (hb : 0 < b ⬝ᵥ b) :
    b ⬝ᵥ residual b y = 0 := by
  rw [residual,dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ hb.ne',
    sub_self]

lemma proportion (b y : V) (hb : 0 < b ⬝ᵥ b) :
    (b ⬝ᵥ y)^2 = (b ⬝ᵥ b)*(y ⬝ᵥ y-(length (residual b y))^2) := by
  rw [lengths]
  simp only [residual,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm y b]
  field_simp
  ring

/-- A quantitative obtuse simplex. The final inequality says its convex hull
contains a ball of radius m about zero. -/
structure Shape (B : Frame ι r) (m : ℝ) : Prop where
  pos : 0 < m
  small : m ≤ 1
  obtuse : ∀ i j, i ≠ j → B i ⬝ᵥ B j ≤ -m
  relation : ∃ z : ι → ℝ, Bᵀ *ᵥ z = 0 ∧ ∀ i, 0 < z i
  span : ∀ y : V, ∃ h, Bᵀ *ᵥ h = y
  ball : ∀ x : V, x ≠ 0 → ∃ i, B i ⬝ᵥ x ≤ -(m*length x)

structure Tests (B : Frame ι r) (e : ℝ) (y : V) : Prop where
  nonneg : 0 ≤ e
  lower : ∀ i, 1 ≤ B i ⬝ᵥ B i
  upper : ∀ i, B i ⬝ᵥ B i ≤ 1+e
  failure : ∀ i j, i ≠ j → ∃ x : V, x ≠ 0 ∧
    x ⬝ᵥ x + (y ⬝ᵥ x)^2 ≤ (B i ⬝ᵥ x)^2 + (B j ⬝ᵥ x)^2

variable {B : Frame ι r} {m e d : ℝ} {y : Fin r → ℝ}

lemma far_bound (H : Shape B m) (h : Tests B e y) (he : 8*e ≤ m^2) :
    y ⬝ᵥ y ≤ 3 ∧ m^2*(y ⬝ᵥ y-1) ≤ 16*e := by
  by_cases ht : y ⬝ᵥ y ≤ 1
  · exact ⟨by linarith,by linarith [h.nonneg,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg m) (sub_nonpos.mpr ht)]⟩
  obtain ⟨z,hz,hp⟩ := H.relation
  have ho (i j) (hij : i ≠ j) : z i*z j*(B i ⬝ᵥ B j) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (hp i) (hp j)) (by linarith [H.obtuse i j hij,H.pos])
  have hny : y ≠ 0 := fun h => ht (by simp [h])
  obtain ⟨i,j,hij,_,hf⟩ := Complete.projected hz (fun i => (hp i).ne') ho y hny (H.span y)
  have hg : m^2 ≤ (B i ⬝ᵥ B j)^2 := by nlinarith [H.obtuse i j hij,H.pos]
  have he' : e ≤ 1 := by nlinarith [H.pos,H.small]
  exact far (lt_of_not_ge ht) H.pos hg h.nonneg he hf
    (exchange_bound h.nonneg he' (h.upper _) (h.upper _) (h.failure i j hij))

private lemma find_bad (H : Shape B m) (j : ι) (x : V) (hx : x ≠ 0)
    (hperp : B j ⬝ᵥ x = 0) (b : ℝ) :
    ∃ i, i ≠ j ∧ (B i ⬝ᵥ x)*b ≤ -(m*length x)*|b| := by
  have hl : 0 < m*length x := mul_pos H.pos (Real.sqrt_pos.mpr (self_pos hx))
  rcases le_total 0 b with hb | hb
  · obtain ⟨i,hi⟩ := H.ball x hx
    refine ⟨i,?_,by rw [abs_of_nonneg hb]; exact mul_le_mul_of_nonneg_right hi hb⟩
    intro he; rw [he,hperp] at hi; linarith
  obtain ⟨i,hi⟩ := H.ball (-x) (neg_ne_zero.mpr hx)
  have hn : length (-x) = length x := by simp [length]
  rw [hn,dotProduct_neg] at hi
  refine ⟨i,?_,?_⟩
  · intro he; rw [he,hperp] at hi; linarith
  rw [abs_of_nonpos hb]
  linarith only [mul_le_mul_of_nonneg_right hi (neg_nonneg.mpr hb)]


lemma near_bound (H : Shape B m) (h : Tests B e y) (he : 8*e ≤ m^2)
    (hd : 0 < d) (hd1 : d ≤ 1) (j : ι)
    (hl : length (residual (B j) y) ≤ d*m^2/256)
    (hdm : (B j ⬝ᵥ y)^2 ≤ 1+(B j ⬝ᵥ B j-1)*(1+y ⬝ᵥ y)) :
    y ⬝ᵥ y ≤ B j ⬝ᵥ B j + d*e/4 := by
  by_cases ht : y ⬝ᵥ y ≤ B j ⬝ᵥ B j
  · linarith only [ht,mul_nonneg hd.le h.nonneg]
  have hu : 0 < B j ⬝ᵥ B j := by linarith [h.lower j]
  have hproj := proportion (B j) y hu
  have hn : residual (B j) y ≠ 0 := by
    intro h0
    rw [h0,length] at hproj
    simp at hproj
    linarith only [hproj,ht,hdm]
  obtain ⟨i,hij,hi⟩ := find_bad H j _ hn (perpendicular (B j) y hu) (B j ⬝ᵥ y)
  have hq := H.obtuse i j hij
  have he' : e ≤ 1 := by nlinarith [H.pos,H.small]
  have hi2 : B i ⬝ᵥ B i ≤ 2 := by linarith only [he',h.upper i]
  have hj2 : B j ⬝ᵥ B j ≤ 2 := by linarith only [he',h.upper j]
  have hq2 : (-(B i ⬝ᵥ B j))^2 ≤ 4 := by
    rw [neg_sq]
    apply (cs (B i) (B j)).trans
    exact (mul_le_mul hi2 hj2 (self_nn _) (by norm_num)).trans (by norm_num)
  have hb := exchange_bound h.nonneg he' (h.upper i) (h.upper j) (h.failure i j hij)
  have ht3 := (far_bound H h he).1
  refine near (l:=length (residual (B j) y)) (a:=B i ⬝ᵥ y) (Real.sqrt_nonneg _) hl hd hd1 H.pos H.small
    (lt_of_not_ge ht) ht3 (by linarith only [hq]) hq2 (h.lower j) hj2 h.nonneg hproj hdm
    ?_ (by rw [neg_neg]; exact hb)
  have hr : (B i ⬝ᵥ residual (B j) y)*(B j ⬝ᵥ y) =
      (B i ⬝ᵥ y)*(B j ⬝ᵥ y) -
        (B i ⬝ᵥ B j)*(y ⬝ᵥ y-(length (residual (B j) y))^2) := by
    rw [show B i ⬝ᵥ residual (B j) y = B i ⬝ᵥ y -
      ((B j ⬝ᵥ y)/(B j ⬝ᵥ B j))*(B i ⬝ᵥ B j) from by
        rw [residual,dotProduct_sub,dotProduct_smul,smul_eq_mul]]
    field_simp
    linarith only [congrArg (fun z => (B i ⬝ᵥ B j)*z) hproj]
  linarith only [hi,hr]

end RA18.Stable

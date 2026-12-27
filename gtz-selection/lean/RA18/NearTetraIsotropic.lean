module
public import RA18.NearTetraNormal
@[expose] public section

/-!
Choosing rows by the isotropic moment identity and obtaining a good
triple in the absence of a high-score row. There is no support-size
restriction on the frame.
-/
open Matrix Finset
noncomputable section
namespace RA18.NearTetra
set_option maxHeartbeats 1200000
set_option linter.style.longLine false

variable {ι : Type} {A : Frame ι 3} {a b c v g e f : Vec} {x y z d : ℝ}

structure Isotropy (A : Frame ι 3) [Fintype ι] (w : ι → ℝ) : Prop where
  nn : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 3
  cov : Volume.isotropic A w

variable [Fintype ι] {w : ι → ℝ}

lemma Isotropy.dot (h : Isotropy A w) (u v : Vec) :
    ∑ i, w i * ((u ⬝ᵥ A i) * (v ⬝ᵥ A i)) = u ⬝ᵥ v := by
  have he : u ⬝ᵥ ((∑ i, w i • vecMulVec (A i) (A i)) *ᵥ v) = u ⬝ᵥ v := by
    rw [show (∑ i, w i • vecMulVec (A i) (A i)) = 1 from h.cov,one_mulVec]
  rw [← he,sum_mulVec,dotProduct_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [smul_mulVec,vecMulVec_mulVec,dotProduct_smul,smul_eq_mul,
    dotProduct_comm (A i) v]
  rfl

lemma Isotropy.above (h : Isotropy A w) (p : ι → ℝ) :
    ∃ i, (∑ j, w j*p j) ≤ 3*p i := by
  classical
  have hs : (univ : Finset ι).Nonempty := by
    by_contra! he
    have hh := h.total
    rw [he,sum_empty] at hh
    norm_num at hh
  obtain ⟨i,_,hi⟩ := univ.exists_max_image p hs
  refine ⟨i,?_⟩
  have he := sum_le_sum (s:=univ) (fun j hj => mul_le_mul_of_nonneg_left (hi j hj) (h.nn j))
  rwa [← sum_mul,h.total] at he

lemma Isotropy.square (h : Isotropy A w) (u : Vec) :
    ∃ i, (u ⬝ᵥ u)/3 ≤ (u ⬝ᵥ A i)^2 := by
  obtain ⟨i,hi⟩ := h.above fun i => (u ⬝ᵥ A i)^2
  simp only [pow_two,h.dot] at hi
  exact ⟨i,by linarith only [hi]⟩

lemma Isotropy.axis_score (h : Isotropy A w) (g e f : Vec) :
    ∃ i, (g ⬝ᵥ g) + 15*((g ⬝ᵥ e)+(g ⬝ᵥ f)+(e ⬝ᵥ f)) ≤
      3*((g ⬝ᵥ A i)^2 + 15*P (g ⬝ᵥ A i) (e ⬝ᵥ A i) (f ⬝ᵥ A i)) := by
  obtain ⟨i,hi⟩ := h.above (fun i =>
    (g ⬝ᵥ A i)^2+15*P (g ⬝ᵥ A i) (e ⬝ᵥ A i) (f ⬝ᵥ A i))
  refine ⟨i,?_⟩
  have he (i : ι) (p : ℝ) : w i*(15*p)=15*(w i*p) := by ring
  simp only [P,pow_two,mul_add,he,sum_add_distrib,← mul_sum,h.dot] at hi
  unfold P
  linarith only [hi]

omit [Fintype ι] in
lemma Main.pair_tests (h : Main A a b c x y z) (hv : Members A v) :
    4/9 ≤ F (-x) (b ⬝ᵥ v) (c ⬝ᵥ v) ∧ 4/9 ≤ F (-y) (c ⬝ᵥ v) (a ⬝ᵥ v) ∧
    4/9 ≤ F (-z) (a ⬝ᵥ v) (b ⬝ᵥ v) := by
  have bound {f : ℝ} (hf : Band (x-1/3) f) : |-f| < 2/3 := by
    rw [abs_neg,abs_lt]
    constructor <;> linarith only [(hf.bounds h.tiny).1,(hf.bounds h.tiny).2.1]
  obtain ⟨hx,hy,hz⟩ := h.bands
  rw [← h.p1,← h.p2,← h.p3]
  exact ⟨h.fails _ _ _ h.mem2 h.mem3 hv (by rw [h.p1]; exact bound hx),
    h.fails _ _ _ h.mem3 h.mem1 hv (by rw [h.p2]; exact bound hy),
    h.fails _ _ _ h.mem1 h.mem2 hv (by rw [h.p3]; exact bound hz)⟩

omit [Fintype ι] in
lemma Main.rough (h : Main A a b c x y z) (hv : Members A v)
    (hs : |axis b c v+axis c a v+axis a b v| ≤ 65/100) :
    Rough (axis b c v) (axis c a v) (axis a b v) := by
  obtain ⟨hl,hu⟩ := h.total (hv.unit h.isUnit)
  obtain ⟨h1,h2,h3⟩ := h.pair_tests hv
  obtain ⟨hx,hy,hz⟩ := h.bands
  unfold F at h1 h2 h3
  refine ⟨hl,hu,hs,?_,?_,?_⟩
  · apply rough_pair h.tiny hx hu
    simp only [axis_eq]
    linarith only [h1]
  · apply rough_pair h.tiny hy (by linarith only [hu])
    simp only [axis_eq]
    linarith only [h2]
  · apply rough_pair h.tiny hz (by linarith only [hu])
    simp only [axis_eq]
    linarith only [h3]

lemma Isotropy.concentrated (h : Isotropy A w) (g e f : Vec)
    (hg : 333/1000 ≤ g ⬝ᵥ g)
    (he : -(1125/1000000) ≤ (g ⬝ᵥ e)+(g ⬝ᵥ f)+(e ⬝ᵥ f))
    (hr : ∀ i, Rough (g ⬝ᵥ A i) (e ⬝ᵥ A i) (f ⬝ᵥ A i)) :
    ∃ i, 321/1000 ≤ (g ⬝ᵥ A i)^2 ∧ (e ⬝ᵥ A i)^2 ≤ 41/10000 ∧
      (f ⬝ᵥ A i)^2 ≤ 41/10000 := by
  obtain ⟨i,hi⟩ := h.axis_score g e f
  exact ⟨i,concentration (hr i) (by linarith only [hi,hg,he])⟩

lemma dot_axis {g e f : Vec} (he : unitVec e) (hf : unitVec f)
    (hg : 333/1000 ≤ g ⬝ᵥ g) (hg' : g ⬝ᵥ g ≤ 334/1000)
    (hu : 321/1000 ≤ (g ⬝ᵥ e)^2) (hv : (g ⬝ᵥ f)^2 ≤ 41/10000) :
    |e ⬝ᵥ f| < 1/3 := by
  unfold unitVec at he hf
  have hu' := cs g e
  rw [he,mul_one] at hu'
  apply axis_angle hg hg' hu hu' hv
  have hu'' := cs ((g ⬝ᵥ g) • e - (g ⬝ᵥ e) • g) f
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    he,hf,dotProduct_comm e g] at hu''
  linarith only [hu'']

lemma Main.axis_impossible (h : Main A a b c x y z) (hi : Isotropy A w)
    (hs : ∀ v, Members A v → |axis b c v+axis c a v+axis a b v| ≤ 65/100) :
    False := by
  have hr (i : ι) := h.rough (member A i) (hs (A i) (member A i))
  have h1 := mid_square h.unit2 h.unit3 h.p1
  have h2 := mid_square h.unit3 h.unit1 h.p2
  have h3 := mid_square h.unit1 h.unit2 h.p3
  obtain ⟨hx,hy,hz⟩ := h.bands
  have m1 : 333/1000 ≤ mid b c ⬝ᵥ mid b c := by
    rw [h1]; linarith only [(hx.bounds h.tiny).2.2.1]
  have m2 : 333/1000 ≤ mid c a ⬝ᵥ mid c a := by
    rw [h2]; linarith only [(hy.bounds h.tiny).2.2.1]
  have m3 : 333/1000 ≤ mid a b ⬝ᵥ mid a b := by
    rw [h3]; linarith only [(hz.bounds h.tiny).2.2.1]
  obtain ⟨c1,c2,c3⟩ := h.mid_gram
  have h0 := (abs_le.mp h.error).1
  obtain ⟨i,ai,bi,ci⟩ := hi.concentrated (mid b c) (mid c a) (mid a b)
    m1 (by linarith only [c1,c2,c3,h0]) hr
  obtain ⟨j,bj,cj,aj⟩ := hi.concentrated (mid c a) (mid a b) (mid b c)
    m2 (by rw [dotProduct_comm (mid c a) (mid b c),dotProduct_comm (mid a b) (mid b c)]
           linarith only [c1,c2,c3,h0]) (fun j => (hr j).rotate)
  obtain ⟨k,ck,ak,bk⟩ := hi.concentrated (mid a b) (mid b c) (mid c a)
    m3 (by rw [dotProduct_comm (mid a b) (mid b c),dotProduct_comm (mid a b) (mid c a)]
           linarith only [c1,c2,c3,h0]) (fun k => (hr k).rotate.rotate)
  have n1 : mid b c ⬝ᵥ mid b c ≤ 334/1000 := by
    rw [h1]; linarith only [(hx.bounds h.tiny).2.2.2]
  have n2 : mid c a ⬝ᵥ mid c a ≤ 334/1000 := by
    rw [h2]; linarith only [(hy.bounds h.tiny).2.2.2]
  exact h.fails.forbid (member A i) (member A j) (member A k)
    (dot_axis (h.isUnit i) (h.isUnit j) m1 n1 ai aj)
    (dot_axis (h.isUnit i) (h.isUnit k) m1 n1 ai ak).le
    (dot_axis (h.isUnit j) (h.isUnit k) m2 n2 bj bk).le

#print axioms Main.axis_impossible
end RA18.NearTetra

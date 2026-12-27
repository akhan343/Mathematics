module
public import RA18.NearTetraIsotropic
@[expose] public section

/-!
A good triple for any isotropic family of real unit vectors with a
maximum-volume triple whose absolute correlations are at most 1/3+1/2000.
No bound on support size or interval computations are used here.
-/
open Matrix Finset
noncomputable section
namespace RA18.NearTetra
set_option maxHeartbeats 1500000
set_option linter.style.longLine false

variable {ι : Type} {A : Frame ι 3} {a b c v : Vec} {x y z d : ℝ}

lemma Main.coefficient_equations (h : Main A a b c x y z) (hv : unitVec v)
    {l m n : ℝ} (he : v=Lin a b c l m n) :
    a ⬝ᵥ v=l-z*m-y*n ∧ b ⬝ᵥ v=m-x*n-z*l ∧ c ⬝ᵥ v=n-y*l-x*m ∧
    l*(a ⬝ᵥ v)+m*(b ⬝ᵥ v)+n*(c ⬝ᵥ v)=1 := by
  have he' := lin_dot a b c v l m n
  rw [← he,show v ⬝ᵥ v=1 from hv] at he'
  refine ⟨?_,?_,?_,he'.symm⟩ <;>
    rw [dotProduct_comm _ v,he,lin_dot] <;>
    simp only [dotProduct_comm b a,dotProduct_comm c b,dotProduct_comm a c,
      h.unit1,h.unit2,h.unit3,h.p1,h.p2,h.p3] <;> ring

lemma Main.big_sum (h : Main A a b c x y z) {l m n : ℝ}
    (hl : |l| ≤ 1) (hm : |m| ≤ 1) (hn : |n| ≤ 1)
    (h1 : a ⬝ᵥ v=l-z*m-y*n) (h2 : b ⬝ᵥ v=m-x*n-z*l) (h3 : c ⬝ᵥ v=n-y*l-x*m)
    (hs : 65/100 < axis b c v+axis c a v+axis a b v) : 19/10 < l+m+n := by
  obtain ⟨hx,hy,hz⟩ := h.bands
  have e1 := coefficient_error h.tiny hy hz hm hn h1
  have e2 := coefficient_error h.tiny hz hx hn hl h2
  have e3 := coefficient_error h.tiny hx hy hl hm h3
  simp only [axis_eq] at hs
  linarith only [hs,(abs_le.mp e1).2,(abs_le.mp e2).2,(abs_le.mp e3).2]

lemma Main.fourth_pair (h : Main A a b c x y z) {f j : Vec} {r t : ℝ}
    (hf : Members A f) (hv : Members A v) (hj : Members A j)
    (hr : Band (x-1/3) r) (hp : |t-r| ≤ 19*(x-1/3)^2) (ht : t=f ⬝ᵥ v) :
    4/9 ≤ F (-t) (f ⬝ᵥ j) ((-v) ⬝ᵥ j) := by
  rw [ht,← dotProduct_neg]
  apply h.fails f (-v) j hf hv.neg hj
  rw [dotProduct_neg,abs_neg,← ht,abs_lt]
  constructor <;> linarith only [(hr.bounds h.tiny).1,(hr.bounds h.tiny).2.1,abs_le.mp hp,
    h.tiny.sq,h.tiny.small]

variable [Fintype ι] {w : ι → ℝ}

theorem Main.high_impossible (h : Main A a b c x y z) (hi : Isotropy A w)
    (hv : Members A v) (hs : 65/100 < axis b c v+axis c a v+axis a b v) : False := by
  obtain ⟨l,m,n,he⟩ := repr h.vol_pos v
  obtain ⟨hl,hm,hn⟩ := coeffs h.mem1 h.mem2 h.mem3 h.volume hv h.vol_pos he
  have hv' := hv.unit h.isUnit
  obtain ⟨h1,h2,h3,h4⟩ := h.coefficient_equations hv' he
  have hl' := h.big_sum hl hm hn h1 h2 h3 hs
  obtain ⟨hx,hy,hz⟩ := h.bands
  have hd := h.tiny
  have hp := corr_bound h.unit1 hv'
  have hq := corr_bound h.unit2 hv'
  have hr := corr_bound h.unit3 hv'
  obtain ⟨hf,hg,hh⟩ := h.pair_tests hv
  obtain ⟨fl,fm,fn⟩ := fourth_row hd hx hy hz hl hm hn hp hq hr h1 h2 h3 h4 hl' hf hg hh
  have hL := (abs_le.mp hl).2
  have hM := (abs_le.mp hm).2
  have hN := (abs_le.mp hn).2
  obtain ⟨h0,hb⟩ := alpha_bounds hd hx hy hz fl fm fn hL hM hN h1 h2 h3 h4 h.low
  have g1 := corr_close hd hy hz h0 h.low hL hM hN hb h1
  have g2 := corr_close (x:=y) hd hz hx (by linarith only [h0]) (by linarith only [h.low])
    hM hN hL (by linarith only [hb]) h2
  have g3 := corr_close (x:=z) hd hx hy (by linarith only [h0]) (by linarith only [h.low])
    hN hL hM (by linarith only [hb]) h3
  obtain ⟨i,ht⟩ := hi.square (mid b c)
  rw [mid_square h.unit2 h.unit3 h.p1] at ht
  change U x/3 ≤ (axis b c (A i))^2 at ht
  rw [axis_eq] at ht
  have j := member A i
  have hj := h.isUnit i
  have ht' := h.normalized hj h0
  simp only [axis_eq] at ht'
  obtain ⟨f1,f2,f3⟩ := h.pair_tests j
  have g4 := h.fourth_pair h.mem1 hv j hx g1 rfl
  have g5 := h.fourth_pair h.mem2 hv j hy g2 rfl
  have g6 := h.fourth_pair h.mem3 hv j hz g3 rfl
  have hlin : (-v) ⬝ᵥ A i = -(l*(a ⬝ᵥ A i)+m*(b ⬝ᵥ A i)+n*(c ⬝ᵥ A i)) := by
    rw [neg_dotProduct,he,lin_dot]
  exact fourth_conflict h.ord h.least h.bound h.strict h.fail
    hl hm hn hp hq hr h1 h2 h3 h4 hl' hf hg hh
    (corr_bound h.unit1 hj) (corr_bound h.unit2 hj) (corr_bound h.unit3 hj)
    (corr_bound (hv.neg.unit h.isUnit) hj) hlin f1 f2 f3 g4 g5 g6 ht ht'

theorem Main.impossible (h : Main A a b c x y z) (hi : Isotropy A w) : False := by
  apply h.axis_impossible hi
  intro v hv
  rw [abs_le]
  constructor
  · by_contra! hn
    apply h.high_impossible hi hv.neg
    simp only [axis,dotProduct_neg] at hn ⊢
    linarith
  · exact le_of_not_gt (h.high_impossible hi hv)


/-- A candidate maximum-volume triple in the small-correlation region. -/
structure Ready (A : Frame ι 3) (a b c : Vec) : Prop where
  mem1 : Members A a
  mem2 : Members A b
  mem3 : Members A c
  top : Top A a b c
  s1 : |b ⬝ᵥ c| ≤ 1/3+1/2000
  s2 : |c ⬝ᵥ a| ≤ 1/3+1/2000
  s3 : |a ⬝ᵥ b| ≤ 1/3+1/2000

omit [Fintype ι] in
lemma Ready.swap (h : Ready A a b c) : Ready A b a c := by
  refine ⟨h.mem2,h.mem1,h.mem3,?_,?_,?_,?_⟩
  · intro i j k
    rw [vol_swap b a]; exact h.top i j k
  · rw [dotProduct_comm]; exact h.s2
  · rw [dotProduct_comm]; exact h.s1
  · rw [dotProduct_comm]; exact h.s3

omit [Fintype ι] in
lemma Ready.rotate (h : Ready A a b c) : Ready A b c a := by
  refine ⟨h.mem2,h.mem3,h.mem1,?_,h.s2,h.s3,h.s1⟩
  intro i j k
  rw [← vol_rot a b c]
  exact h.top i j k

lemma orient (a c : Vec) : ∃ a' : Vec, (a'=a ∨ a'= -a) ∧ c ⬝ᵥ a'= -|c ⬝ᵥ a| := by
  rcases le_total 0 (c ⬝ᵥ a) with hp|hp
  · exact ⟨-a,Or.inr rfl,by rw [dotProduct_neg,abs_of_nonneg hp]⟩
  · exact ⟨a,Or.inl rfl,by rw [abs_of_nonpos hp,neg_neg]⟩

lemma Ready.weak_ordered (h : Ready A a b c) (hu : UnitFamily A) (hi : Isotropy A w)
    (h1 : |a ⬝ᵥ b| ≤ |c ⬝ᵥ a|) (h2 : |c ⬝ᵥ a| ≤ |b ⬝ᵥ c|) (hn : WeakMiss A) :
    |b ⬝ᵥ c| ≤ 1/3 := by
  by_contra! hbig
  obtain ⟨a',ha,ha'⟩ := orient a c
  obtain ⟨b',hb,hb'⟩ := orient b c
  rw [dotProduct_comm c b',dotProduct_comm c b] at hb'
  have ha'' : Members A a' := by rcases ha with rfl|rfl; exact h.mem1; exact h.mem1.neg
  have hb'' : Members A b' := by rcases hb with rfl|rfl; exact h.mem2; exact h.mem2.neg
  have hn' : |-(a' ⬝ᵥ b')| ≤ |c ⬝ᵥ a| := by
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      simpa only [neg_dotProduct,dotProduct_neg,abs_neg] using h1
  have hv : Vol a' b' c=Vol a b c := by
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · rfl
    · rw [vol_swap a',vol_flip,vol_swap]
    · rw [vol_flip]
    · rw [vol_flip,vol_swap a,vol_flip,vol_swap]
  have hm : Main A a' b' c |b ⬝ᵥ c| |c ⬝ᵥ a| (-(a' ⬝ᵥ b')) :=
    ⟨hu,ha'',hb'',h.mem3,fun i j k => (h.top i j k).trans_eq hv.symm,hb',ha',
      by rw [neg_neg],h.s1,h2,hn',hbig,hn⟩
  exact hm.impossible hi

lemma Ready.ordered (h : Ready A a b c) (hu : UnitFamily A) (hi : Isotropy A w)
    (h1 : |a ⬝ᵥ b| ≤ |c ⬝ᵥ a|) (h2 : |c ⬝ᵥ a| ≤ |b ⬝ᵥ c|) : Winner A := by
  by_contra hn
  have hb := h.weak_ordered hu hi h1 h2 (missing hu hn).weak
  exact hn (small_wins hu h.mem1 h.mem2 h.mem3 (h1.trans (h2.trans hb))
    (by rw [dotProduct_comm]; exact h2.trans hb) hb)

lemma Ready.winner (h : Ready A a b c) (hu : UnitFamily A) (hi : Isotropy A w) :
    Winner A := by
  rcases le_total |b ⬝ᵥ c| |c ⬝ᵥ a| with h12|h21
  · rcases le_total |c ⬝ᵥ a| |a ⬝ᵥ b| with h23|h32
    · apply h.swap.rotate.rotate.ordered hu hi <;>
        simp only [dotProduct_comm c b,dotProduct_comm a c,dotProduct_comm b a] <;> assumption
    · rcases le_total |a ⬝ᵥ b| |b ⬝ᵥ c| with h31|h13
      · apply h.swap.ordered hu hi <;>
          simp only [dotProduct_comm c b,dotProduct_comm a c,dotProduct_comm b a] <;> assumption
      · exact h.rotate.ordered hu hi h13 h32
  · rcases le_total |b ⬝ᵥ c| |a ⬝ᵥ b| with h13|h31
    · exact h.rotate.rotate.ordered hu hi h21 h13
    · rcases le_total |a ⬝ᵥ b| |c ⬝ᵥ a| with h32|h23
      · exact h.ordered hu hi h32 h21
      · apply h.swap.rotate.ordered hu hi <;>
          simp only [dotProduct_comm c b,dotProduct_comm a c,dotProduct_comm b a] <;> assumption

/-- Any finite isotropic family of unit directions in three dimensions
has a good triple if it admits a maximizing triple satisfying the three
displayed correlation bounds. The maximality hypothesis tests every triple
of labels, allowing repeats (which have zero determinant). -/
theorem near_tetra (A : Frame ι 3) (w : ι → ℝ) (hu : ∀ i, A i ⬝ᵥ A i = 1)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 3) (hi : Volume.isotropic A w)
    (i j k : ι) (hm : ∀ l m n, Vol (A l) (A m) (A n) ≤ Vol (A i) (A j) (A k))
    (h1 : |A j ⬝ᵥ A k| ≤ 1/3+1/2000) (h2 : |A k ⬝ᵥ A i| ≤ 1/3+1/2000)
    (h3 : |A i ⬝ᵥ A j| ≤ 1/3+1/2000) :
    ∃ e : Fin 3 ↪ ι, floorAt 3 (rows A e) := by
  have h : Ready A (A i) (A j) (A k) :=
    ⟨member A i,member A j,member A k,hm,h1,h2,h3⟩
  exact h.winner hu (w:=w) ⟨hw,ht,hi⟩

#print axioms near_tetra
end RA18.NearTetra


module
public import RA18.SeriesDual
@[expose] public section
/-! Choosing longest representatives of parallel classes under arbitrary real row scales. -/
open Matrix Finset
noncomputable section
namespace RA18.Series
open Contact Cuts Equality
variable {ι κ : Type} [Fintype ι] [Fintype κ] {r k : ℕ}
variable {A : Frame ι r} {B : Frame κ r} {f : κ → ι} {w : κ → ℝ}

def repeatRows (A : Frame ι r) (f : κ → ι) := A.submatrix f id

structure Merge (B : Frame κ r) (D : Frame ι r) (f : κ → ι)
    (g : ι ↪ κ) (l : κ → ℝ) : Prop where
  sec : ∀ i, f (g i) = i
  same : ∀ i, B (g i) = D i
  nz : ∀ i, l i ≠ 0
  bound : ∀ i, (l i)^2 ≤ 1
  rel : ∀ i, B i = l i • D (f i)

omit [Fintype ι] in
theorem choose_rows (h : Scaled (repeatRows A f) B) (hs : Function.Surjective f) :
    ∃ (D : Frame ι r) (g : ι ↪ κ) (l : κ → ℝ), Scaled A D ∧ Merge B D f g l := by
  classical
  obtain ⟨u,hu,hB⟩ := h
  have pick (i : ι) : ∃ j, f j = i ∧ ∀ k, f k = i → (u k)^2 ≤ (u j)^2 := by
    obtain ⟨p,hp⟩ := hs i
    obtain ⟨a,ha,he⟩ := exists_max_image (univ.filter fun j => f j = i)
      (fun j => (u j)^2) ⟨p,by simp [hp]⟩
    exact ⟨a,(mem_filter.mp ha).2,fun k hk => he k (by simp [hk])⟩
  choose q hq hmax using pick
  let g : ι ↪ κ := ⟨q,Function.LeftInverse.injective (show Function.LeftInverse f q from hq)⟩
  let D := B.submatrix g id
  have hD (i) : D i = u (q i) • A i := by
    change B (q i) = _
    rw [hB]
    change _ • A (f (q i)) = _
    rw [hq]
  refine ⟨D,g,fun j => u j/u (q (f j)),⟨_,fun i => hu (q i),hD⟩,
    hq,fun i => rfl,fun j => div_ne_zero (hu _) (hu _),fun j => ?_,fun j => ?_⟩
  · rw [div_pow,div_le_one (sq_pos_of_ne_zero (hu _))]
    exact hmax _ _ rfl
  rw [hD,smul_smul,div_mul_cancel₀ _ (hu _)]
  exact hB j

variable {D : Frame ι r} {g : ι ↪ κ} {l : κ → ℝ}

omit [Fintype ι] [Fintype κ] in
lemma Merge.full (h : Merge B D f g l) (hb : RA18.full B) : RA18.full D := by
  intro x y e
  apply hb
  funext i
  change B i ⬝ᵥ x = B i ⬝ᵥ y
  rw [h.rel i,smul_dotProduct,smul_dotProduct]
  exact congrArg (l i • ·) (congrFun e (f i))

omit [Fintype ι] [Fintype κ] in
lemma Merge.saved (h : Merge B D f g l) (S : Finset ι) (x : Fin r → ℝ) :
    sample B (S.map g) x = sample D S x := by
  rw [sample,sum_map,sample]
  exact sum_congr rfl fun i _ => by change (B (g i) ⬝ᵥ x)^2 = _;rw [h.same];rfl

omit [Fintype ι] [Fintype κ] in
lemma Merge.image [DecidableEq ι] (h : Merge B D f g l) {T : Finset κ}
    (ht : RowBasis B T) : RowBasis D (T.image f) := by
  intro x hx
  obtain ⟨i,hi,he⟩ := ht x hx
  exact ⟨f i,mem_image_of_mem _ hi,fun e => he (by rw [h.rel i,smul_dotProduct,e,smul_zero])⟩

omit [Fintype ι] [Fintype κ] in
lemma Merge.restore [DecidableEq ι] (h : Merge B D f g l) {T : Finset κ}
    (hc : T.card=r) (ht : RowBasis B T) (he : ∀ j, (l j)^2=1) (x : Fin r → ℝ) :
    sample D (T.image f) x = sample B T x := by
  have hs : (T.image f).card=T.card := le_antisymm card_image_le (hc ▸ rb_card (h.image ht))
  rw [sample,sum_image (card_image_iff.mp hs),sample]
  apply sum_congr rfl
  intro j _
  change (D _ ⬝ᵥ x)^2 = (B j ⬝ᵥ x)^2
  rw [h.rel j,smul_dotProduct,smul_eq_mul,mul_pow,he,one_mul]

def group [DecidableEq ι] (f : κ → ι) (l w : κ → ℝ) (i : ι) :=
  ∑ j ∈ univ.filter (fun j => f j=i), w j * (l j)^2

lemma grouped [DecidableEq ι] (f : κ → ι) (l w : κ → ℝ) (a : ι → ℝ) :
    ∑ i, group f l w i * a i = ∑ j, w j * (l j)^2 * a (f j) := by
  simp only [group,sum_mul,sum_filter]
  rw [sum_comm]
  simp

lemma Merge.cost [DecidableEq ι] (h : Merge B D f g l) (w : κ → ℝ) (x : Fin r → ℝ) :
    Contact.cost D (group f l w) x = Contact.cost B w x := by
  rw [Contact.cost,grouped,Contact.cost]
  apply sum_congr rfl
  intro j _
  change _ = w j * (B j ⬝ᵥ x)^2
  rw [h.rel,smul_dotProduct,smul_eq_mul,mul_pow,mul_assoc]
  rfl

omit [Fintype ι] in
lemma Merge.pos [DecidableEq ι] (h : Merge B D f g l) (hw : ∀ j, 0 < w j)
    (i : ι) : 0 < group f l w i :=
  sum_pos (fun j _ => mul_pos (hw j) (sq_pos_of_ne_zero (h.nz j)))
    ⟨g i, by simp [h.sec]⟩

lemma Merge.mass [DecidableEq ι] (h : Merge B D f g l) (hw : ∀ j, 0 < w j) :
    Contact.mass (group f l w) ≤ Contact.mass w ∧
      (Contact.mass (group f l w) = Contact.mass w → ∀ j, (l j)^2=1) := by
  have hg := grouped f l w (fun _ => 1)
  simp only [mul_one] at hg
  have hl (i : κ) (_hi : i ∈ univ) := mul_le_of_le_one_right (hw i).le (h.bound i)
  unfold Contact.mass;rw [hg]
  refine ⟨sum_le_sum hl,fun he i => ?_⟩
  by_contra hn
  exact he.not_lt (sum_lt_sum hl ⟨i,mem_univ _,mul_lt_of_lt_one_right (hw i)
    (lt_of_le_of_ne (h.bound i) hn)⟩)

lemma Merge.down [DecidableEq ι] (h : Merge B D f g l) (hw : ∀ j, 0 < w j)
    (hf : Feasible B w) : Feasible D (group f l w) := by
  refine ⟨fun i => (h.pos hw i).le,(h.mass hw).1.trans hf.2.1,fun T => ?_⟩
  obtain ⟨x,hx,he⟩ := hf.2.2 ⟨T.val.map g,by rw [card_map,T.property]⟩
  refine ⟨x,hx,?_⟩
  rw [h.cost,← h.saved]
  exact he

theorem Exact.repeatRows (h : Exact A) (hs : Function.Surjective f) :
    Exact (Series.repeatRows A f) := by
  classical
  intro B hB hb w hw hf
  obtain ⟨D,g,l,hd,he⟩ := choose_rows hB hs
  obtain ⟨hm,ht⟩ := h _ hd (he.full hb) _ (he.pos hw) (he.down hw hf)
  have hw1 := le_antisymm hf.2.1 (hm.ge.trans (he.mass hw).1)
  have hl := (he.mass hw).2 (hm.trans hw1.symm)
  refine ⟨hw1,fun T hc hT x => ?_⟩
  have hp := he.image hT
  have hcard : (T.image f).card = r := le_antisymm (card_image_le.trans hc.le) (rb_card hp)
  rw [← he.restore hc hT hl,← he.cost]
  exact ht _ hcard hp x

#print axioms Exact.repeatRows
end RA18.Series

module
public import RA18.StableBound
public import RA18.Complete
@[expose] public section
/-! A finite quantitative stability criterion in arbitrary rank.
The coordinates have already been changed to make the gap the identity.
Weights may be zero, including on the exceptional rows. -/
open Matrix Finset
noncomputable section
namespace RA18.Stable
open Contact Complete
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
variable {A : Frame ι r} {S L : Finset ι} {w : ι → ℝ} {m d : ℝ}

def base (A : Frame ι r) (S : Finset ι) : Frame (↥S) r :=
  A.submatrix Subtype.val id

def excess (A : Frame ι r) (k : ι) := A k ⬝ᵥ A k - 1
def total (A : Frame ι r) (S : Finset ι) := ∑ i ∈ S, excess A i

omit [DecidableEq ι] in
lemma trace (hs : S.card = r+1) (he : IdentityGap A w S) :
    (∑ k, w k * excess A k) = total A S + 1 - mass w := by
  have h := sum_congr (rfl : (univ : Finset (Fin r)) = univ)
    (fun j _ => he (Pi.single j 1))
  simp only [sample,Contact.cost,mulVec,dotProduct_single,Pi.single_eq_same,
    mul_one,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at h
  rw [sum_comm,sum_comm (s := univ) (t := univ)] at h
  simp only [total,excess,mass,dotProduct,mul_sub,mul_one,sum_sub_distrib,
    sum_const,nsmul_eq_mul,hs,Nat.cast_add,Nat.cast_one,mul_sum,← sq]
  linarith only [h]

lemma lower (hf : Feasible A w) (hs : S.card = r+1) (he : IdentityGap A w S)
    (i : ι) (hi : i ∈ S) : 0 ≤ excess A i := by
  obtain ⟨x,hx,h⟩ := hf.2.2 ⟨S.erase i,by rw [card_erase_of_mem hi,hs]; omega⟩
  change sample A (S.erase i) x ≤ Contact.cost A w x at h
  have hlo : x ⬝ᵥ x ≤ (A i ⬝ᵥ x)^2 := by
    linarith only [he x,remove (A:=A) i hi x,h]
  exact sub_nonneg.mpr (le_of_mul_le_mul_right (by rw [one_mul]; exact hlo.trans (cs _ _))
    (self_pos hx))

lemma tests (hf : Feasible A w) (hs : S.card = r+1) (he : IdentityGap A w S)
    {k : ι} (hk : k ∉ S) :
    Tests (base A S) (total A S) (A k) := by
  have h0 := lower hf hs he
  refine ⟨sum_nonneg h0, fun i => sub_nonneg.mp (h0 i i.property),?_,?_⟩
  · intro i
    have h := single_le_sum h0 i.property
    exact (sub_le_iff_le_add'.mp h)
  intro i j hij
  have hi := i.property
  have hj : j.val ∈ S.erase i.val :=
    mem_erase.mpr ⟨fun h => hij (Subtype.ext h.symm),j.property⟩
  let T := (S.erase i.val).erase j.val
  have hkt : k ∉ T := by simp [T,hk]
  have ht : (insert k T).card = r := by
    rw [card_insert_of_notMem hkt]
    unfold T
    rw [card_erase_of_mem hj,card_erase_of_mem hi,hs]
    have h := card_pos.mpr ⟨j.val,hj⟩
    rw [card_erase_of_mem hi,hs] at h
    omega
  obtain ⟨x,hx,htest⟩ := hf.2.2 ⟨insert k T,ht⟩
  have ht' : (A k ⬝ᵥ x)^2 + sample A T x ≤ Contact.cost A w x := by
    change sample A (insert k T) x ≤ _ at htest
    unfold sample at htest
    rw [sum_insert hkt] at htest
    exact htest
  refine ⟨x,hx,?_⟩
  change _ ≤ (A i.val ⬝ᵥ x)^2 + (A j.val ⬝ᵥ x)^2
  unfold T at ht'
  linarith only [ht',he x,remove (A:=A) _ hi x,remove (A:=A) _ hj x]

/-- S indexes representatives. L indexes all clustered rows. A(k) outside L
has no individual size constraint. -/
structure Clusters (A : Frame ι r) (w : ι → ℝ) (S L : Finset ι)
    (p : ι → ι) (m d : ℝ) : Prop where
  size : S.card = r+1
  gap : IdentityGap A w S
  shape : Shape (base A S) m
  margin : 8*total A S ≤ m^2
  δpos : 0 < d
  δle : d ≤ 1
  included : S ⊆ L
  assigned : ∀ k ∈ L, p k ∈ S
  fixed : ∀ i ∈ S, p i = i
  budget : ∀ i ∈ S, ∑ k ∈ L with p k = i, w k ≤ 1-d
  exceptions : ∑ k ∈ Lᶜ, w k ≤ d*m^2/64
  radius : ∀ k ∈ L, length (residual (A (p k)) (A k)) ≤ d*m^2/256
  maximal : ∀ k ∈ L, (A (p k) ⬝ᵥ A k)^2 ≤
    1+excess A (p k)*(1+A k ⬝ᵥ A k)

variable {p : ι → ι}

lemma clusters_sum (C : Clusters A w S L p m d) (hf : Feasible A w) :
    (∑ k ∈ L, w k*excess A k) ≤ (1-d)*total A S + d*total A S/4 := by
  have h0 := lower hf C.size C.gap
  have ht : 0 ≤ total A S := sum_nonneg h0
  have hi (k : ι) (hk : k ∈ L) : excess A k ≤ excess A (p k) + d*total A S/4 := by
    by_cases hj : k ∈ S
    · rw [C.fixed k hj]
      exact le_add_of_nonneg_right (div_nonneg (mul_nonneg C.δpos.le ht) (by norm_num))
    have hm : A k ⬝ᵥ A k ≤ A (p k) ⬝ᵥ A (p k) + d*total A S/4 :=
      near_bound C.shape (tests hf C.size C.gap hj) C.margin C.δpos C.δle
        ⟨p k,C.assigned k hk⟩ (C.radius k hk) (C.maximal k hk)
    unfold excess; linarith
  have hb : (∑ k ∈ L, w k*excess A (p k)) ≤ (1-d)*total A S := by
    have hsub : ∀ k ∈ L, p k ∈ S := C.assigned
    rw [← sum_fiberwise_of_maps_to (g := p) hsub]
    unfold total
    rw [mul_sum]
    refine sum_le_sum (fun i hi' => ?_)
    have h3 : (∑ k ∈ L with p k = i, w k*excess A (p k)) =
        (∑ k ∈ L with p k = i, w k)*excess A i := by
      rw [sum_mul]
      exact sum_congr rfl fun k hk => by rw [(mem_filter.mp hk).2]
    rw [h3]
    exact mul_le_mul_of_nonneg_right (C.budget i hi') (h0 i hi')
  have hw : (∑ k ∈ L, w k) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ L) (fun k _ _ => hf.1 k)).trans hf.2.1
  calc
    _ ≤ ∑ k ∈ L, w k*(excess A (p k) + d*total A S/4) :=
      sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hi k hk) (hf.1 k)
    _ ≤ _ := by
      simp only [mul_add,sum_add_distrib,← sum_mul]
      refine add_le_add hb ?_
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hw
        (div_nonneg (mul_nonneg C.δpos.le ht) (by norm_num : (0:ℝ) ≤ 4))

lemma remainder_sum (C : Clusters A w S L p m d) (hf : Feasible A w) :
    (∑ k ∈ Lᶜ, w k*excess A k) ≤ d*total A S/4 := by
  have ht : 0 ≤ total A S := sum_nonneg (lower hf C.size C.gap)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos C.shape.pos)
  rw [mul_sum]
  calc
    _ ≤ ∑ k ∈ Lᶜ, w k*(16*total A S) := by
      refine sum_le_sum fun k hk => ?_
      have hs : k ∉ S := fun h => (mem_compl.mp hk) (C.included h)
      have hb := (far_bound C.shape (tests hf C.size C.gap hs) C.margin).2
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hb (hf.1 k)
    _ ≤ _ := by
      rw [← sum_mul]
      linarith only [mul_le_mul_of_nonneg_right C.exceptions ht]


theorem boundary (C : Clusters A w S L p m d) (hf : Feasible A w) :
    mass w = 1 ∧ total A S = 0 ∧ GoodDeletions A w S := by
  have he := trace C.size C.gap
  rw [← sum_add_sum_compl L] at he
  have h1 := clusters_sum C hf
  have h2 := remainder_sum C hf
  have ht : 0 ≤ total A S := sum_nonneg (lower hf C.size C.gap)
  have hz : total A S = 0 := by
    apply le_antisymm _ ht
    apply le_of_mul_le_mul_left _ C.δpos
    linarith only [he,h1,h2,hf.2.1]
  refine ⟨by rw [hz] at he h1 h2; linarith only [he,h1,h2,hf.2.1],hz,?_⟩
  intro i hi x
  have hl : excess A i ≤ total A S := single_le_sum (lower hf C.size C.gap) hi
  have hn : A i ⬝ᵥ A i ≤ 1 := by unfold excess at hl; linarith only [hl,hz]
  have hs := mul_le_mul_of_nonneg_right hn (self_nn x)
  linarith only [hs,cs (A i) x,C.gap x,remove (A:=A) _ hi x]

theorem selection (C : Clusters A w S L p m d) (hw : ∀ i, 0 ≤ w i)
    (hs : mass w ≤ 1) :
    ∃ T : Choice ι r, Covers A w T := by
  by_contra! h
  have hf : Feasible A w := by
    refine ⟨hw,hs,?_⟩
    intro T
    obtain ⟨x,hx⟩ : ∃ x, sample A T.val x < Contact.cost A w x := by
      by_contra! hh; exact h T hh
    exact ⟨x,fun he => by simp [he,Contact.cost,sample] at hx,hx.le⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by rw [C.size];omega)
  exact h ⟨S.erase i,by rw [card_erase_of_mem hi,C.size];omega⟩
    ((boundary C hf).2.2 i hi)

end RA18.Stable

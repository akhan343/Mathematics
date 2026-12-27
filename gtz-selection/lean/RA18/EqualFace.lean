module
public import RA18.EqualDual
@[expose] public section
/-! Equality on a simplex of positive masses. -/
open Matrix Finset
noncomputable section
namespace RA18.Equality
open Contact Complete Cuts
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r k : ℕ}
variable {A : Frame ι r} {C : Frame ι k} {S : Finset ι} {w : ι → ℝ}

omit [DecidableEq ι] in
lemma ones (A : Frame ι 1) (hf : Feasible A w) (hw : ∀ i, 0 < w i)
    (i : ι) : Paid A w {i} := by
  let e : Fin 1 → ℝ := fun _ => 1
  let d := Contact.cost A w e
  have hz (x : Fin 1 → ℝ) (j : ι) :
      ((A *ᵥ x) j)^2 = (x 0)^2 * ((A *ᵥ e) j)^2 := by
    simp [e,mulVec,dotProduct]; ring
  have he (x : Fin 1 → ℝ) : Contact.cost A w x = (x 0)^2 * d := by
    unfold d Contact.cost
    simp only [hz x,mul_sum]
    exact sum_congr rfl (fun j _ => by ring)
  have hbound (j : ι) : ((A *ᵥ e) j)^2 ≤ d := by
    obtain ⟨x,hx,ht⟩ := hf.2.2 ⟨{j},by simp⟩
    change sample A {j} x ≤ Contact.cost A w x at ht
    have hn : x 0 ≠ 0 := fun h => hx (funext fun p => by rw [Subsingleton.elim p 0];exact h)
    rw [sample,sum_singleton,he,hz x] at ht
    exact le_of_mul_le_mul_left ht (sq_pos_of_ne_zero hn)
  have hd : d ≤ ((A *ᵥ e) i)^2 := by
    by_contra! h
    have hlt : d < ∑ j, w j * d :=
      sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hbound j) (hw j).le)
        ⟨i,mem_univ _,mul_lt_mul_of_pos_left h (hw i)⟩
    rw [← sum_mul] at hlt
    exact hlt.not_ge (mul_le_of_le_one_left ((sq_nonneg _).trans h.le) hf.2.1)
  intro x
  rw [he,sample,sum_singleton,hz x]
  exact mul_le_mul_of_nonneg_left hd (sq_nonneg _)

lemma below_one (hs : mass w ≤ 1) (hw : ∀ i, 0 < w i) (hn : 2 ≤ Fintype.card ι)
    (i : ι) : w i < 1 := by
  have hh := sum_pos (s:=univ.erase i) (fun j _ => hw j)
    (card_pos.mp (by rw [card_erase_of_mem (mem_univ _),card_univ];omega))
  rw [sum_erase_eq_sub (mem_univ i)] at hh
  exact (sub_pos.mp hh).trans_le hs

theorem simplex (hr : 1 ≤ r) (hn : Fintype.card ι = r+1)
    (hf : Feasible A w) (hw : ∀ i, 0 < w i)
    (hp : Spanning A w) : GoodDeletions A w univ := by
  obtain ⟨D,hD,ho⟩ := kernel_frame A hn.ge
  have hl := below_one hf.2.1 hw (by omega)
  have hf' := feasible_complement hn ho (full_of_spanning hp) hD hw hl hf
  intro i _
  have hh := paid_complement (card_singleton i) ho hD hw hl (ones _ hf' hw i)
  have he : ({i} : Finset ι)ᶜ = univ.erase i := by ext j;simp
  rwa [he] at hh

def Represents (A : Frame ι r) (w : ι → ℝ) (S : Finset ι) (u : ι → ℝ) :=
  (∀ i ∈ S, 0 < u i) ∧ ∑ i ∈ S, u i ≤ 1 ∧
    ∀ x, ∑ i ∈ S, u i * ((A *ᵥ x) i)^2 = Contact.cost A w x

abbrev restrict (A : Frame ι r) (S : Finset ι) := A.submatrix (fun i : S => i.val) id
abbrev inside (u : ι → ℝ) (S : Finset ι) := fun i : S => u i.val
variable {u : ι → ℝ}

omit [DecidableEq ι] in
lemma Represents.cost (h : Represents A w S u) (x : Fin r → ℝ) :
    Contact.cost (restrict A S) (inside u S) x = Contact.cost A w x := by
  rw [← h.2.2 x,← sum_coe_sort]
  rfl

omit [DecidableEq ι] in
lemma Represents.feasible (h : Represents A w S u) (hf : Feasible A w) :
    Feasible (restrict A S) (inside u S) := by
  refine ⟨fun i => (h.1 _ i.property).le,?_,?_⟩
  · unfold mass inside; rw [sum_coe_sort];exact h.2.1
  rintro ⟨T,hT⟩
  let f := Function.Embedding.subtype (· ∈ S)
  obtain ⟨x,hx,he⟩ := hf.2.2 ⟨T.map f,by simp [hT]⟩
  refine ⟨x,hx,?_⟩
  change sample A (T.map f) x ≤ Contact.cost A w x at he
  rw [sample,sum_map] at he
  rw [h.cost]
  exact he

omit [DecidableEq ι] in
lemma Represents.spanning (h : Represents A w S u) (hp : Spanning A w) :
    Spanning (restrict A S) (inside u S) := fun x hx => (h.cost x).symm ▸ hp x hx

lemma Represents.large (h : Represents A w S u) (hr : 2 ≤ r)
    (hf : Feasible A w) (hp : Spanning A w) : r < S.card := by
  have ha := full_of_spanning (h.spanning hp)
  have hs := LinearMap.finrank_le_finrank_of_injective
    (show Function.Injective (restrict A S).mulVecLin from ha)
  simp only [Module.finrank_pi,Fintype.card_fin,Fintype.card_coe] at hs
  by_contra! hn
  have hf' := h.feasible hf
  have hl := below_one hf'.2.1 (fun i => h.1 _ i.property) (by rw [Fintype.card_coe];omega)
  obtain ⟨x,hx,he⟩ := hf'.2.2 ⟨univ,by rw [card_univ,Fintype.card_coe];omega⟩
  have hz : (restrict A S) *ᵥ x ≠ 0 := fun e => hx (ha (e.trans (mulVec_zero _).symm))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  apply he.not_gt
  exact sum_lt_sum (fun j _ => mul_le_of_le_one_left (sq_nonneg _) (hl j).le)
    ⟨i,mem_univ _,mul_lt_of_lt_one_left (sq_pos_of_ne_zero hi) (hl i)⟩

lemma Represents.transfer (h : Represents A w S u) {B : Finset (↥S)} (hb : B.card=r+1)
    (hc : GoodDeletions (restrict A S) (inside u S) B) :
    ∃ T : Finset ι, T.card = r+1 ∧ GoodDeletions A w T := by
  let f := Function.Embedding.subtype (· ∈ S)
  refine ⟨B.map f,(card_map _).trans hb,?_⟩
  intro i hi x
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  specialize hc j hj x
  rw [← h.cost,← map_erase,sample,sum_map]
  exact hc

theorem Represents.simple (h : Represents A w S u) (hr : 2 ≤ r)
    (hf : Feasible A w) (hp : Spanning A w) (hs : S.card ≤ r+1) :
    ∃ T : Finset ι, T.card = r+1 ∧ GoodDeletions A w T := by
  have hn := h.large hr hf hp
  have he : Fintype.card (↥S) = r+1 := by rw [Fintype.card_coe];omega
  exact h.transfer (card_univ.trans he) (simplex (by omega) he (h.feasible hf)
    (fun i => h.1 _ i.property) (h.spanning hp))

theorem plane (A : Frame ι 2) (hf : Feasible A w) (hp : Spanning A w) :
    ∃ T : Finset ι, T.card = 3 ∧ GoodDeletions A w T := by
  obtain ⟨t,u,ht,hu,hm,he⟩ := Higher.moments A w hf.1
  exact Represents.simple (A:=A) (S:=t) (u:=u)
    ⟨hu,hm.trans hf.2.1,he⟩ le_rfl hf hp (by exact ht)

#print axioms simplex
#print axioms plane
end RA18.Equality

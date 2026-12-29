module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic

/-!
# A heterogeneous stationary intersection bound

Each i labels a type of subspace. The dimension of a sum depends only
on its profile. A proper sum has trivial common intersection over all
realizations of its profile avoiding a fixed label.
-/
@[expose] public section
noncomputable section
namespace TR31.Stationary
open Module

variable {ι K V : Type} [DecidableEq ι] [Fintype ι]
variable [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

abbrev Label (ι : Type) := ι × ℕ
abbrev Family (ι K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  Label ι → Submodule K V
abbrev Samples (ι : Type) := Finset (Label ι)

def profile (S : Samples ι) (i : ι) := (S.filter (fun a => a.1 = i)).card
def weight (d : ι → ℕ) (S : Samples ι) := ∑ a ∈ S, d a.1
def rank (X : Family ι K V) (S : Samples ι) := finrank K ↥(S.sup X)
def overlap (X : Family ι K V) (x : Label ι) (S : Samples ι) :=
  finrank K (X x ⊓ S.sup X : Submodule K V)

structure General (X : Family ι K V) (d : ι → ℕ) : Prop where
  dim : ∀ x, finrank K (X x) = d x.1
  uniform : ∀ S T, profile S = profile T → rank X S = rank X T
  escapes : ∀ S, rank X S < finrank K V → ∀ (x : Label ι) (v : V), v ≠ 0 →
    ∃ T, profile T = profile S ∧ x ∉ T ∧ v ∉ T.sup X

variable {d : ι → ℕ} {X : Family ι K V} {S T : Samples ι} {x y z : Label ι} {D : ℕ}

lemma weight_eq (d : ι → ℕ) (S : Samples ι) :
    weight d S = ∑ i, profile S i * d i := by
  unfold weight
  rw [← Finset.sum_fiberwise S Prod.fst]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_congr (s₂ := S.filter fun a => a.1 = i)
    (g := fun _ => d i) rfl (fun a ha => congrArg d (Finset.mem_filter.mp ha).2)]
  simp [profile]

lemma weight_congr (d : ι → ℕ) (h : profile S = profile T) :
    weight d S = weight d T := by rw [weight_eq,weight_eq,h]

omit [Fintype ι] in
lemma weight_insert (d : ι → ℕ) (hx : x ∉ S) :
    weight d (insert x S) = d x.1 + weight d S := Finset.sum_insert hx

omit [Fintype ι] in
lemma profile_insert (hx : x ∉ S) (i : ι) :
    profile (insert x S) i = profile S i + if x.1 = i then 1 else 0 := by
  simp only [profile,Finset.filter_insert]
  split <;> simp [hx]

omit [Fintype ι] in
lemma profile_insert_congr (h : profile S = profile T)
    (hx : x ∉ S) (hy : y ∉ T) (he : x.1 = y.1) :
    profile (insert x S) = profile (insert y T) := by
  funext i
  rw [profile_insert hx,profile_insert hy,h,he]

omit [Fintype ι] in
lemma has_partner (h : profile S = profile T) (hy : y ∈ S) (hy' : y ∉ T) :
    ∃ z ∈ T, z ∉ S ∧ z.1 = y.1 := by
  by_contra! hc
  let A := S.filter (fun a => a.1 = y.1)
  let B := T.filter (fun a => a.1 = y.1)
  have hs : B ⊆ A := by
    intro z hz
    obtain ⟨hz,hz'⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨by by_contra h'; exact hc z hz h' hz',hz'⟩
  have he : B = A := Finset.eq_of_subset_of_card_le hs (congrFun h y.1).le
  have ha : y ∈ A := Finset.mem_filter.mpr ⟨hy,rfl⟩
  rw [← he] at ha
  exact hy' (Finset.mem_filter.mp ha).1

omit [Fintype ι] [FiniteDimensional K V] in
/-- Move from one profile realization to another by one-label exchanges,
stopping when the vector first leaves the sum. -/
lemma exchange_path {S : Samples ι} (h : profile S = profile T) (hx : x ∉ S) (hx' : x ∉ T)
    {v : V} (hv : v ∈ S.sup X) (hv' : v ∉ T.sup X) :
    ∃ U y z, profile U = profile S ∧ x ∉ U ∧ y ∈ U ∧ z ∉ U ∧ x ≠ z ∧ y.1 = z.1 ∧
      v ∈ U.sup X ∧ v ∉ (insert z (U.erase y)).sup X := by
  by_cases hs : S ⊆ T
  · exact (hv' (Finset.sup_mono (f:=X) hs hv)).elim
  obtain ⟨y,hy,hy'⟩ := Finset.not_subset.mp hs
  obtain ⟨z,hz,hz',he⟩ := has_partner h hy hy'
  let W := insert z (S.erase y)
  have hW : profile W = profile S := by
    have h₀ := profile_insert_congr (S:=S.erase y) rfl
      (show z ∉ S.erase y by simp [hz']) (Finset.notMem_erase y S) he
    rwa [Finset.insert_erase hy] at h₀
  have hne : x ≠ z := by intro e; exact hx' (e.symm ▸ hz)
  by_cases hw : v ∈ W.sup X
  · have hxW : x ∉ W := by simp [W,hne,hx]
    have lt : (W \ T).card < (S \ T).card := by
      apply Finset.card_lt_card
      rw [show W = _ from rfl,Finset.insert_sdiff_of_mem _ hz]
      constructor
      · exact Finset.sdiff_subset_sdiff (Finset.erase_subset _ _) (Finset.Subset.refl _)
      · intro hs'
        exact Finset.notMem_erase y S (Finset.mem_sdiff.mp
          (hs' (Finset.mem_sdiff.mpr ⟨hy,hy'⟩))).1
    obtain ⟨U,a,b,hU,rest⟩ := exchange_path (hW.trans h) hxW hx' hw hv'
    exact ⟨U,a,b,hU.trans hW,rest⟩
  exact ⟨S,y,z,rfl,hx,hy,hz',hne,he.symm,hv,hw⟩
termination_by (S \ T).card

namespace General
variable (g : General X d)
include g

omit [Fintype ι] in
lemma insert_rank (S : Samples ι) (x : Label ι) :
    rank X (insert x S) + overlap X x S = d x.1 + rank X S := by
  unfold rank overlap
  rw [Finset.sup_insert,Submodule.finrank_sup_add_finrank_inf_eq,g.dim]

omit [Fintype ι] in
lemma rank_le (S : Samples ι) : rank X S ≤ weight d S := by
  induction S using Finset.induction_on with
  | empty => simp [rank,weight]
  | insert x S hx ih =>
    rw [weight_insert _ hx]
    have := g.insert_rank S x
    omega

omit [Fintype ι] in
lemma overlap_eq (h : profile S = profile T) (hx : x ∉ S) (hy : y ∉ T)
    (he : x.1 = y.1) : overlap X x S = overlap X y T := by
  have h₁ := g.insert_rank S x
  rw [g.uniform S T h,he,g.uniform _ _ (profile_insert_congr h hx hy he)] at h₁
  exact Nat.add_left_cancel (h₁.trans (g.insert_rank T y).symm)

omit [Fintype ι] in
lemma overlap_le (S : Samples ι) (x : Label ι) : overlap X x S ≤ d x.1 := by
  rw [← g.dim x]
  exact Submodule.finrank_mono inf_le_left

omit [Fintype ι] in
/-- If a fresh subspace meets a proper sum, at least one type has a
strict marginal effect on the dimension of the intersection. The same
one-label replacement witnesses the forward and backward strict changes. -/
lemma exchange (hx : x ∉ S) (hS : rank X S < finrank K V) (hpos : 0 < overlap X x S) :
    ∃ U y z, profile U = profile S ∧ x ∉ U ∧ y ∈ U ∧ z ∉ U ∧ x ≠ z ∧ y.1 = z.1 ∧
      overlap X x (U.erase y) < overlap X x U ∧
      overlap X x U < overlap X x (insert z U) := by
  have hn : Nontrivial ↥(X x ⊓ S.sup X : Submodule K V) :=
    Module.finrank_pos_iff.mp hpos
  obtain ⟨v,hv⟩ := exists_ne (0 : ↥(X x ⊓ S.sup X : Submodule K V))
  have hv' : (v : V) ≠ 0 := fun h => hv (Subtype.ext h)
  obtain ⟨T,hT,hxt,ht⟩ := g.escapes _ hS x v hv'
  obtain ⟨U,y,z,hU,hxU,hy,hz,he,hcol,hu,hw⟩ :=
    exchange_path hT.symm hx hxt v.property.2 ht
  let W := insert z (U.erase y)
  have hW : profile W = profile U := by
    have h₀ := profile_insert_congr (S:=U.erase y) rfl
      (show z ∉ U.erase y by simp [hz]) (Finset.notMem_erase y U) hcol.symm
    rwa [Finset.insert_erase hy] at h₀
  have h₁ : U.erase y ⊆ W := Finset.subset_insert _ _
  have h₂ : W ⊆ insert z U := Finset.insert_subset_insert _ (Finset.erase_subset _ _)
  refine ⟨U,y,z,hU,hxU,hy,hz,he,hcol,?_,?_⟩
  · apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_not_ge (inf_le_inf_left _ (Finset.sup_mono (Finset.erase_subset _ _))) ?_
    intro hh
    exact hw (Finset.sup_mono (f:=X) h₁ (hh (show (v:V) ∈ X x ⊓ U.sup X from ⟨v.property.1,hu⟩)).2)
  · have hxW : x ∉ W := by simp [W,he,hxU]
    rw [← g.overlap_eq hW hxW hxU rfl]
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_not_ge (inf_le_inf_left _ (Finset.sup_mono h₂)) ?_
    intro hh
    exact hw (hh (show (v:V) ∈ X x ⊓ (insert z U).sup X from
      ⟨v.property.1,Finset.sup_mono (f:=X) (Finset.subset_insert _ _) hu⟩)).2

omit g [Fintype ι] in
lemma bound_congr (h : profile S = profile T) (hs : ∀ a ∈ S, d a.1 ≤ D) :
    ∀ a ∈ T, d a.1 ≤ D := by
  intro a ha
  by_cases h' : a ∈ S
  · exact hs a h'
  obtain ⟨z,hz,_,he⟩ := has_partner h.symm ha h'
  rw [← he]
  exact hs z hz

omit [Fintype ι] in
lemma force (j : ℕ) {S : Samples ι} (hx : x ∉ S) (hD : ∀ a ∈ S, d a.1 ≤ D)
    (hpos : 0 < overlap X x S) (hr : rank X S + j*D < finrank K V) :
    overlap X x S + j < d x.1 := by
  induction j generalizing S with
  | zero =>
    obtain ⟨U,y,z,hU,hxU,_,_,_,_,_,h⟩ := g.exchange hx (by omega) hpos
    rw [← g.overlap_eq hU hxU hx rfl, Nat.add_zero]
    exact h.trans_le (g.overlap_le _ _)
  | succ j ih =>
    rw [Nat.succ_mul] at hr
    obtain ⟨U,y,z,hU,hxU,hy,hz,he,hcol,_,h⟩ := g.exchange hx (by omega) hpos
    have hu := bound_congr hU.symm hD
    have hv : d z.1 ≤ D := hcol ▸ hu y hy
    have hr' := g.insert_rank U z
    rw [g.uniform _ _ hU] at hr'
    have hi := ih (S:=insert z U) (by simp [he,hxU])
      (by simpa only [Finset.forall_mem_insert] using And.intro hv hu) (by omega) (by omega)
    rw [← g.overlap_eq hU hxU hx rfl]
    omega

omit [Fintype ι] in
/-- Every new type of dimension m contributes exactly m dimensions
provided the old rank plus (m-1)D is strictly below the ambient dimension. -/
theorem prefix_rank (hx : x ∉ S) (hD : ∀ a ∈ S, d a.1 ≤ D)
    (h : rank X S + (d x.1-1)*D < finrank K V) :
    rank X (insert x S) = d x.1 + rank X S := by
  have hz : overlap X x S = 0 := by
    by_contra! hc
    have := g.force (d x.1-1) hx hD (by omega) h
    omega
  simpa only [hz,Nat.add_zero] using g.insert_rank S x

omit [Fintype ι] in
theorem «prefix» (hx : x ∉ S) (hD : ∀ a ∈ S, d a.1 ≤ D) (hs : rank X S = weight d S)
    (h : weight d S + (d x.1-1)*D < finrank K V) :
    rank X (insert x S) = weight d (insert x S) := by
  rw [g.prefix_rank hx hD (by rwa [hs]),weight_insert _ hx,hs]

omit [Fintype ι] in
/-- Uniform bound independent of the number of different types. -/
theorem independent (S : Samples ι) (hD : ∀ a ∈ S, d a.1 ≤ D)
    (h : weight d S + (D-1)^2 ≤ finrank K V) : rank X S = weight d S := by
  induction S using Finset.induction_on with
  | empty => simp [rank,weight]
  | insert x S hx ih =>
    rw [Finset.forall_mem_insert] at hD
    rw [weight_insert _ hx] at h
    have hs := ih hD.2 (by omega)
    by_cases hz : d x.1 = 0
    · have ho := g.overlap_le S x
      have hi := g.insert_rank S x
      rw [weight_insert _ hx]
      omega
    apply g.prefix hx hD.2 hs
    have hle : d x.1 - 1 ≤ D-1 := by omega
    have hd : (d x.1-1)*D < d x.1+(D-1)^2 := by
      rw [show (d x.1-1)*D = (d x.1-1)*(D-1)+(d x.1-1) by
        conv => lhs; rhs; rw [show D = (D-1)+1 by omega]
        ring, pow_two]
      have := Nat.mul_le_mul_right (D-1) hle
      omega
    omega

theorem independent_profile (S : Samples ι) (hD : ∀ i, d i ≤ D)
    (h : (∑ i,profile S i*d i) + D*(∑ i,d i) ≤ finrank K V) :
    rank X S = ∑ i, profile S i*d i := by
  rw [← weight_eq] at h ⊢
  let b := min D (∑ i,d i)
  have h₁ (a : Label ι) : d a.1 ≤ b :=
    le_min (hD _) (Finset.single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  have h₂ : (b-1)^2 ≤ D * ∑ i,d i := by
    rw [pow_two]
    exact Nat.mul_le_mul (Nat.sub_le _ _ |>.trans (min_le_left _ _))
      (Nat.sub_le _ _ |>.trans (min_le_right _ _))
  exact g.independent S (fun x _ => h₁ x) (by omega)

end General

def fresh (S : Samples ι) (i : ι) : Label ι := (i,S.sup Prod.snd+1)

omit [Fintype ι] [DecidableEq ι] in
lemma fresh_notMem (S : Samples ι) (i : ι) : fresh S i ∉ S := by
  intro h
  have := Finset.le_sup (f:=Prod.snd) h
  exact (Nat.not_succ_le_self _) this

def delta (X : Family ι K V) (S : Samples ι) (i : ι) := overlap X (fresh S i) S
def total (X : Family ι K V) (S : Samples ι) := ∑ i, delta X S i

namespace General
variable (g : General X d)
include g

omit [Fintype ι] in
lemma delta_eq (hx : x ∉ S) : delta X S x.1 = overlap X x S :=
  g.overlap_eq rfl (fresh_notMem _ _) hx rfl

omit [Fintype ι] in
lemma delta_mono (h : S ⊆ T) (i : ι) : delta X S i ≤ delta X T i := by
  have h₁ : fresh T i ∉ S := fun he => fresh_notMem _ _ (h he)
  change delta X S (fresh T i).1 ≤ _
  rw [g.delta_eq h₁]
  exact Submodule.finrank_mono (inf_le_inf_left _ (Finset.sup_mono h))

lemma total_eq (h : profile S = profile T) : total X S = total X T :=
  Finset.sum_congr rfl (fun i _ =>
    g.overlap_eq h (fresh_notMem S i) (fresh_notMem T i) rfl)

omit [Fintype ι] in
lemma overlap_bound (hx : x ∉ S) (hS : rank X S < finrank K V) :
    overlap X x S ≤ d x.1-1 := by
  by_cases h : overlap X x S = 0
  · omega
  have := g.force (D := S.sup (fun a => d a.1)) 0 hx
    (fun a ha => Finset.le_sup (f:=fun a => d a.1) ha) (by omega) (by simpa using hS)
  omega

omit [Fintype ι] in
lemma independent_of_zero (S : Samples ι) (h : ∀ i, delta X S i = 0) :
    rank X S = weight d S := by
  induction S using Finset.induction_on with
  | empty => simp [rank,weight]
  | insert x S hx ih =>
    have h' (i : ι) : delta X S i = 0 :=
      Nat.eq_zero_of_le_zero ((g.delta_mono (Finset.subset_insert x S) i).trans_eq (h i))
    have he := g.insert_rank S x
    rw [← g.delta_eq hx,h',ih h',Nat.add_zero] at he
    rw [he,weight_insert d hx]

lemma deficit (S : Samples ι) (hD : ∀ a ∈ S, d a.1 ≤ D)
    (hS : rank X S < finrank K V) :
    weight d S ≤ rank X S + total X S*(D-1) := by
  by_cases hz : ∀ i, delta X S i = 0
  · rw [g.independent_of_zero S hz]
    omega
  push Not at hz
  obtain ⟨i,hi⟩ := hz
  obtain ⟨U,y,z,hU,hxU,hy,_,_,_,hl,_⟩ := g.exchange (fresh_notMem S i) hS
    (Nat.pos_of_ne_zero hi)
  have h₁ : total X (U.erase y) < total X U := by
    apply Finset.sum_lt_sum
    · exact fun j _ => g.delta_mono (Finset.erase_subset _ _) j
    · refine ⟨i,Finset.mem_univ _,?_⟩
      change delta X (U.erase y) (fresh S i).1 < delta X U (fresh S i).1
      rw [g.delta_eq (show fresh S i ∉ U.erase y by simp [hxU]),g.delta_eq hxU]
      exact hl
  have hu := bound_congr hU.symm hD
  have hr := g.uniform U S hU
  have h₂ : rank X (U.erase y) < finrank K V :=
    lt_of_le_of_lt (Submodule.finrank_mono (Finset.sup_mono (Finset.erase_subset _ _)))
      (hr.trans_lt hS)
  have h₃ : total X (U.erase y) < total X S := h₁.trans_eq (g.total_eq hU)
  have h₄ := deficit (U.erase y) (fun a ha => hu a (Finset.mem_erase.mp ha).2) h₂
  have h₅ := g.overlap_bound (Finset.notMem_erase y U) h₂
  have h₆ := g.insert_rank (U.erase y) y
  have h₇ := weight_insert d (Finset.notMem_erase y U)
  rw [Finset.insert_erase hy] at h₆ h₇
  have h₈ := Nat.mul_le_mul_right (D-1) h₃
  rw [Nat.succ_mul] at h₈
  have := hu y hy
  have := weight_congr d hU
  omega
termination_by total X S

/-- A filling bound from reverse exchanges. -/
theorem filling (S : Samples ι) (hD : ∀ i, d i ≤ D)
    (h : finrank K V + (D-1)*(∑ i, (d i-1)) ≤ weight d S) :
    rank X S = finrank K V := by
  by_contra! hc
  have hs : rank X S < finrank K V := lt_of_le_of_ne (Submodule.finrank_le _) hc
  have hl := g.deficit S (fun a _ => hD _) hs
  have ht : total X S ≤ ∑ i, (d i-1) :=
    Finset.sum_le_sum (fun i _ => g.overlap_bound (fresh_notMem S i) hs)
  have := Nat.mul_le_mul_left (D-1) ht
  rw [Nat.mul_comm (D-1) (total X S)] at this
  omega

#print axioms prefix_rank
#print axioms independent
#print axioms independent_profile
#print axioms filling
end General
end TR31.Stationary

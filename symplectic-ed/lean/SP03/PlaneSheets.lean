module
public import SP03.PlaneExclusive

/-! Disjoint regions of exact cardinality on a neighbourhood of an independent diagonal. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


open Filter Topology
variable {m : ℕ} {U X Y : ComplexMat m} {A B E F : Frame m ℂ} {x : State m ℂ}


variable {c n : ℕ} {d : Idx m → ℂ}

def Sheet (U X : ComplexMat m) :=
  central U X ∧ X.rank=2 ∧ UniqueAt U X
def sheets (U : ComplexMat m) (c : ℕ) (P : ComplexMat m → Prop) :=
  ListOf U c (fun x => Sheet U x ∧ P x)

theorem join_sheets {P Q : ComplexMat m → Prop}
    (s : sheets U c P) (t : sheets U n Q) (h : ∀ X, P X → Q X → False) :
    sheets U (c+n) (fun x => P x ∨ Q x) := by
  obtain ⟨V,e,g⟩ := ListOf.add s t (fun X x y => h X x.2 y.2)
  refine ⟨V,e,fun i => ⟨(g i).1,?_⟩⟩
  rcases (g i).2 with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨a,.inl b⟩
  · exact ⟨a,.inr b⟩

theorem short_sheets (s : Supplies n c) (a : AlgebraicIndependent ℚ d) :
    sheets (diagonal d) (c*m.choose n) (Size n) := by
  choose V h b using fun S : choices m n => s a S
  let I := Fin c × choices m n
  let G (i : I) := V i.2 i.1
  have v : Function.Injective G := by
    rintro ⟨i,S⟩ ⟨j,T⟩ e
    change V S i=V T j at e
    have w : S=T := by
      apply Subtype.ext
      ext k
      rw [← (b S i).2,← (b T j).2,e]
    subst T
    exact Prod.ext (h _ e) rfl
  let e : I ≃ Fin (c*m.choose n) := Fintype.equivFinOfCardEq (by simp [I,choices])
  refine ⟨G ∘ e.symm,v.comp e.symm.injective,fun j => ?_⟩
  simp only [Function.comp_apply,G]
  obtain ⟨⟨E,x,h,r⟩,g⟩ := b (e.symm j).2 (e.symm j).1
  rw [← r] at g ⊢
  exact ⟨h.persists,⟨h.centre.1,h.centre.2,h.unique⟩,_,g⟩

theorem long_sheets (a : AlgebraicIndependent ℚ d) :
    sheets (diagonal d) (128*m.choose 4) Slice.Four.FourRows := by
  obtain ⟨e⟩ := Slice.Four.exact_centres a
  refine ⟨fun i => (e.symm i).val,Subtype.val_injective.comp e.symm.injective,fun i => ?_⟩
  have k := (e.symm i).property
  exact ⟨four_persists a _,⟨k.1,Slice.Four.rank k.2.1,four_unique a _⟩,k.2.2⟩

theorem all_sheets (a : AlgebraicIndependent ℚ d) :
    sheets (diagonal d) (predicted m)
      (fun X => (Size 2 X ∨ Size 3 X) ∨ Slice.Four.FourRows X) := by
  have t := join_sheets (short_sheets two a) (short_sheets three a)
    (fun _ h g => by have := size_unique h g; omega)
  refine join_sheets t (long_sheets a) ?_
  rintro X (h|h) f <;> have := four_le h f <;> omega

def InRegion (u : Coords m) (W : Set (Coords m)) :=
  {x : Centre (matrixOf u) 2 // flat x.val ∈ W}
def Outside (u : Coords m) (W : Set (Coords m)) :=
  {x : Centre (matrixOf u) 2 // flat x.val ∉ W}

theorem at_most_one (h : UniqueAt U X) :
    ∃ W ∈ 𝓝 (flat X), ∀ᶠ u in 𝓝 (flat U), ∀ y z : Centre (matrixOf u) 2,
      flat y.val ∈ W → flat z.val ∈ W → y=z := by
  obtain ⟨b,g⟩ := h
  rw [nhds_prod_eq,eventually_prod_iff] at g
  obtain ⟨p,i,q,j,k⟩ := g
  refine ⟨{x | q x},j,?_⟩
  filter_upwards [i] with u v
  have a (y : Centre (matrixOf u) 2) (e : q (flat y.val)) : y.val=b u := by
    have t := k v e
    simp only [matrix_flat] at t
    exact t y.property.1 y.property.2
  exact fun y z r s => Subtype.ext ((a y r).trans (a z s).symm)

theorem neighborhoods {P : ComplexMat m → Prop} (h : sheets U c P) :
    ∃ (X : Fin c → ComplexMat m) (W : Fin c → Set (Coords m)),
      (∀ i, Sheet U (X i) ∧ P (X i) ∧ W i ∈ 𝓝 (flat (X i)) ∧ IsCompact (W i)) ∧
      (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧
      ∀ᶠ u in 𝓝 (flat U), ∀ i, ∃! z : Centre (matrixOf u) 2, flat z.val ∈ W i := by
  obtain ⟨V,x,b⟩ := h
  choose R r t using fun i => at_most_one (b i).2.1.2.2
  let W (i : Fin c) := R i ∩ {y | ∀ j, i ≠ j → dist y (flat (V i)) < dist y (flat (V j))}
  have near (i : Fin c) : W i ∈ 𝓝 (flat (V i)) := by
    apply inter_mem (r i)
    change ∀ᶠ y in 𝓝 (flat (V i)), ∀ j, i ≠ j → dist y (flat (V i)) < dist y (flat (V j))
    apply eventually_all.mpr
    intro j
    by_cases a : i=j
    · exact Eventually.of_forall fun _ ne => (ne a).elim
    have u : flat (V i) ≠ flat (V j) := fun e => a (x (Matrix.ext fun k l => congrFun e (k,l)))
    have l : dist (flat (V i)) (flat (V i)) < dist (flat (V i)) (flat (V j)) := by
      rw [dist_self]; exact dist_pos.mpr u
    exact (show ∀ᶠ y in 𝓝 (flat (V i)), dist y (flat (V i)) < dist y (flat (V j)) from
      (isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)).mem_nhds l
      ).mono fun _ v _ => v
  choose K small sub comp using fun i => LocallyCompactSpace.local_compact_nhds _ _ (near i)
  refine ⟨V,K,fun i => ⟨(b i).2.1,(b i).2.2,small i,comp i⟩,?_,eventually_all.mpr fun i => ?_⟩
  · exact fun i j a => Set.disjoint_left.mpr fun y u v =>
      lt_asymm ((sub i u).2 j a) ((sub j v).2 i a.symm)
  · filter_upwards [t i,(b i).1 _ (small i)] with u g f
    obtain ⟨z,k⟩ := f
    exact ⟨z,k,fun y l => g y z (sub i l).1 (sub i k).1⟩

end SP03.Series.Gauge.Plane
end


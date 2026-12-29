module
public import TR31.OpeningFrame

/-!
# An exact pair transfer onto coordinate masks

The second frame has just its zeroth axis displaced. Ordinary cofactor
masks are unchanged when wedged with the displacement direction. For
a mixed mask, the two almost-matching tangent columns differ by exactly
the desired normal vector.
-/

@[expose] public section
noncomputable section
namespace TR31.Opening
open exteriorPower
open Transfer (V inc e tail inside forget front prepend)
open Node (full)
open Binary (support masks wedgeBasis)

variable {p n a x : ℕ}

def shifted (n : ℕ) (t : ℂ) (i : Fin n) :=
  inc n (axes n i) + (if i.val=0 then t • e n else 0)

theorem projected (t : ℂ) (f : Fin p → Fin n) :
    wedgeTangent ℂ (axes n ∘ f) ≤ (wedgeTangent ℂ (shifted n t ∘ f)).map (forget p n) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨l,u⟩,rfl⟩
  let y := Function.update (shifted n t ∘ f) l (inc n u)
  refine ⟨ιMulti ℂ _ y,Submodule.subset_span ⟨(l,inc n u),rfl⟩,?_⟩
  rw [forget,map_apply_ιMulti]
  apply congrArg (ιMulti ℂ p)
  funext j
  by_cases hj : j = l
  · simp [hj,y]
  · by_cases h : (f j).val = 0 <;> simp [hj,y,shifted,h]

theorem front_same (t : ℂ) (I : Rows p n) :
    ιMulti ℂ (p+1) (Fin.cons (e n) (shifted n t ∘ order I)) =
      front p n (wedgeBasis p n I) := by
  unfold wedgeBasis
  rw [basis_apply]
  change _ = front p n (ιMulti ℂ p (axes n ∘ order I))
  rw [Transfer.front_apply]
  let w : Fin (p+1) → V (n+1) := Fin.cons (e n) (inc n ∘ axes n ∘ order I)
  by_cases he : ∃ i, (order I i).val = 0
  · obtain ⟨i,hi⟩ := he
    have ht : Fin.cons (e n) (shifted n t ∘ order I) =
        Function.update w i.succ (w i.succ + t • e n) := by
      funext j
      cases j using Fin.cases with
      | zero => rw [Function.update_of_ne (Fin.succ_ne_zero _).symm]; rfl
      | succ j =>
        by_cases hj : j = i
        · subst j
          simp [w,shifted,hi]
        · have hk : (order I j).val ≠ 0 := fun h =>
            hj ((order I).injective (Fin.ext (h.trans hi.symm)))
          simp [w,shifted,hj,hk]
    rw [ht,AlternatingMap.map_update_add,Function.update_eq_self,
      AlternatingMap.map_update_smul]
    have hz : ιMulti ℂ (p+1) (Function.update w i.succ (e n)) = 0 := by
      apply AlternatingMap.map_eq_zero_of_eq _ _ (i:=0) (j:=i.succ) _ (Fin.succ_ne_zero _).symm
      rw [Function.update_self,Function.update_of_ne (Fin.succ_ne_zero _).symm]
      rfl
    rw [hz,smul_zero,add_zero]
  · push Not at he
    have hw : shifted n t ∘ order I = inc n ∘ axes n ∘ order I := by
      funext i
      simp [shifted,he]
    rw [hw]

theorem facet {f : Fin (p+1) → Fin n} (hf : Covers f a) (t : ℂ)
    {I : Rows p n} (hI : I.val = support n x) (h : within x a) :
    front p n (wedgeBasis p n I) ∈ wedgeTangent ℂ (shifted n t ∘ f) := by
  rw [← front_same]
  apply mem_wedgeTangent_of_almost _ _ 0
  intro j hj
  obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
  obtain ⟨k,hk⟩ := hf _ (within_bits h (bit hI i))
  exact Submodule.subset_span ⟨k,congrArg (shifted n t) hk⟩

variable [NeZero n]

def marked (I : Rows p n) (t : ℂ) :=
  prepend p (n+1) (shifted n t 0) (inside p n (wedgeBasis p n I))

theorem mixed {f : Fin (p+1) → Fin n} (hf : Covers f a) (t : ℂ)
    (hp : 0 < p) (ha : a.testBit 0) {I : Rows p n} (hI : I.val = support n x)
    (hz : ¬x.testBit 0) (h : near x a) :
    marked I t ∈ wedgeTangent ℂ (shifted n t ∘ f) := by
  obtain ⟨l,hl⟩ := near_bits hp hI h
  unfold marked wedgeBasis
  rw [basis_apply]
  change prepend p (n+1) _ (inside p n (ιMulti ℂ p (axes n ∘ order I))) ∈ _
  rw [Transfer.inside_apply,Transfer.prepend_apply]
  apply mem_wedgeTangent_of_almost _ _ l.succ
  intro j hj
  cases j using Fin.cases with
  | zero =>
    obtain ⟨k,hk⟩ := hf 0 ha
    exact Submodule.subset_span ⟨k,congrArg (shifted n t) hk⟩
  | succ i =>
    obtain ⟨k,hk⟩ := hf _ (hl i (fun h => hj (congrArg Fin.succ h)))
    have hne : (order I i).val ≠ 0 := fun h => hz (h ▸ bit hI i)
    refine Submodule.subset_span ⟨k,?_⟩
    simp [hk,shifted,hne]

theorem marked_sub (I : Rows p n) :
    marked I 1 - marked I 0 = front p n (wedgeBasis p n I) := by
  simp [marked,shifted,front]

/-- A common pair suffices for all prescribed subsets of the two mask lists. -/
theorem pair (hp : 2 ≤ p) (hn : p+3 ≤ n) :
    ∃ u v : Fin (p+1) → V (n+1),
      (∀ g : List ℕ, (∀ x ∈ g, horizontal (p+1) x) →
        masks (p+1) n g ≤ (wedgeTangent ℂ u ⊔ wedgeTangent ℂ v).map (forget (p+1) n)) ∧
      (∀ g : List ℕ, (∀ x ∈ g, vertical (p+1) x) →
        (masks p n g).map (front p n) ≤ wedgeTangent ℂ u ⊔ wedgeTangent ℂ v) := by
  obtain ⟨⟨f,hf⟩,⟨g,hg⟩⟩ := heads (p:=p+1) (n:=n) (by omega) hn
  refine ⟨shifted n 0 ∘ f,shifted n 1 ∘ g,?_,?_⟩
  · intro b hb
    rw [Submodule.map_sup]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,I,hI,rfl⟩
    have h := hb x hx
    simp only [horizontal,Bool.or_eq_true] at h
    rcases h with ha|ha
    · exact Submodule.mem_sup_left (projected 0 f (tangent_mask hf (by omega) hI ha))
    · exact Submodule.mem_sup_right (projected 1 g (tangent_mask hg (by omega) hI ha))
  · intro b hb
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,I,hI,rfl⟩
    apply Submodule.mem_comap.mpr
    have hx' := hb x hx
    simp only [vertical,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at hx'
    rcases hx' with (ha|ha)|⟨⟨hz,hx₁⟩,hx₂⟩
    · exact Submodule.mem_sup_left (facet hf 0 hI ha)
    · exact Submodule.mem_sup_right (facet hg 1 hI ha)
    · have ha : (full (p+1)).testBit 0 := by simp [full]
      have ha' : (other (p+1)).testBit 0 := by
        simp [other,full]
        omega
      rw [← marked_sub]
      exact Submodule.sub_mem _
        (Submodule.mem_sup_right (mixed hg 1 (by omega) ha' hI (by simp [hz]) hx₂))
        (Submodule.mem_sup_left (mixed hf 0 (by omega) ha hI (by simp [hz]) hx₁))

#print axioms pair
end TR31.Opening

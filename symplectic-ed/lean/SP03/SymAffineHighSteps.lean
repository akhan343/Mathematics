module
public import SP03.SymAffineHighWords

/-! Check only products by an invariant at most as large as the first
one in the given word. If a smaller first letter is present, exchange it
with the multiplier and appeal to the preceding filtered piece. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.High
open SymmetricCut SymmetricCut.Compressed SymRank PrimeFiber
open Series.Gauge.Plane.Pole.Compress MvPolynomial Module
open _root_.SP03.SymmetricCut.Compressed.Pencil
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

/-- The smaller factor need only exist in the projected filtered space. -/
theorem commute {n : ℕ} {a : Fin n → Alg} {U V W : Submodule k Alg}
    (upper : U ≤ W) (words : U ≤ listSpan k a) (prior : step g V ≤ U)
    (routes : ∀ i j, g i * a j ∈ W ∨ ∃ r < i, ∃ z ∈ V, a j = g r * z) :
    step g U ≤ W := by
  have h (i : Fin 11) : U ≤ W.comap (LinearMap.mulLeft k (g i)) := by
    induction i using WellFounded.induction (measure Fin.val).wf with
    | h i ih =>
      apply words.trans
      apply list_le
      intro j
      change g i * a j ∈ W
      rcases routes i j with t|⟨r,hr,z,hz,e⟩
      · exact t
      rw [e,mul_left_comm]
      exact ih r hr (prior (step_times hz i))
  exact sup_le upper (iSup_le fun i => Submodule.map_le_iff_le_comap.mpr (h i))

def count5 (i : Fin 11) : ℕ :=
  if i.val=1 then 894 else if i.val=2 then 714 else if i.val=3 then 434 else
  if i.val=4 then 199 else if i.val=5 then 6 else 0

def count6 (i : Fin 11) : ℕ :=
  if i.val=0 then 1349 else if i.val=1 then 148 else 0

theorem counts : (∑ i, count5 i) = 2247 ∧ (∑ i, count6 i) = 1497 := by decide +kernel

def Fifth : Prop :=
  ∀ (i : Fin 11) (j : Fin 1854), j.val < count5 i → X (Marked.anchor i) * four j ∈ collapsed

def Sixth : Prop :=
  ∀ (i : Fin 11) (j : Fin 3423), j.val < count6 i → X (Marked.anchor i) * low j ∈ total

def lowSpace := listSpan k (image ∘ low)
def highSpace := U₅ ⊔ listSpan k (image ∘ high)

theorem projected5 : collapsed ≤ lowSpace.comap image :=
  sup_le (lift_list low (in_list k (image ∘ low))) (recycled_zero.trans (by
    intro y hy
    change image y ∈ lowSpace
    rw [LinearMap.mem_ker.mp hy]
    exact lowSpace.zero_mem))

theorem projected6 : total ≤ highSpace.comap image :=
  sup_le (lower_in.trans (Submodule.comap_mono le_sup_left))
    (lift_list high (fun i => Submodule.mem_sup_right (in_list k (image ∘ high) i)))

theorem classify5 (i : Fin 11) (j : ℕ) :
    lead j < i ∨ j < count5 i ∨ i = 0 ∨ i = 1 ∧ 894 ≤ j ∧ j < 1042 := by
  simp only [Fin.lt_def,← Fin.val_inj,Fin.val_zero,Fin.val_one,lead,count5]
  split_ifs <;> simp <;> omega

theorem classify6 (i : Fin 11) (j : ℕ) :
    lead5 j < i ∨ j < count6 i ∨ i = 0 ∧ 1349 ≤ j := by
  simp only [Fin.lt_def,← Fin.val_inj,Fin.val_zero,lead5,count6]
  split_ifs <;> simp <;> omega

theorem five_into (old : sector 4 ≤ listSpan k (image ∘ four)) {W : Submodule k Alg}
    (keep : lowSpace ≤ W)
    (e : ∀ (i : Fin 11) (j : Fin 1854), j.val < count5 i → g i * image (four j) ∈ W) :
    U₅ ≤ W := by
  have up : sector 4 ≤ lowSpace :=
    old.trans (list_le fun i => in_list k (image ∘ low) ⟨1569+i.val,by omega⟩)
  have prev : step g (sector 3) ≤ sector 4 := (recurrence 1).ge
  refine (advance 2).trans (commute (up.trans keep) old prev ?_)
  intro i j
  rw [Function.comp_apply]
  by_cases h : j.val < 1421
  · rcases classify5 i j.val with a|a|rfl|⟨rfl,l,r⟩
    · exact Or.inr ⟨_,a,four_split j h⟩
    · exact Or.inl (e i j a)
    · left
      rw [← extract0 j ⟨148+j.val,by omega⟩ h rfl]
      exact keep (in_list k (image ∘ low) _)
    left
    let t : Fin 3423 := ⟨j.val-894,by omega⟩
    rw [← extract1 j t (by simp [t]; omega) (by simp [t]; omega)]
    exact keep (in_list k (image ∘ low) t)
  exact Or.inl (keep (up (prev (step_times (four_prior j (by omega)) i))))

theorem six_into (old : U₅ ≤ lowSpace) {W : Submodule k Alg} (keep : highSpace ≤ W)
    (e : ∀ (i : Fin 11) (j : Fin 3423), j.val < count6 i → g i * image (low j) ∈ W) :
    step g U₅ ≤ W := by
  have prev : step g (sector 4) ≤ U₅ := (recurrence 2).ge
  refine commute ((show U₅ ≤ highSpace from le_sup_left).trans keep) old prev ?_
  intro i j
  rw [Function.comp_apply]
  by_cases h : j.val < 1569
  · rcases classify6 i j.val with a|a|⟨rfl,l⟩
    · exact Or.inr ⟨_,a,low_split j h⟩
    · exact Or.inl (e i j a)
    left
    let t : Size := ⟨j.val-1349,by omega⟩
    rw [← extract6 t j (by simp [t]; omega)]
    exact keep (Submodule.mem_sup_right (in_list k (image ∘ high) t))
  exact Or.inl (keep (Submodule.mem_sup_left (prev (step_times (low_prior j (by omega)) i))))

theorem five (old : sector 4 ≤ listSpan k (image ∘ four)) (e : Fifth) :
    U₅ ≤ lowSpace := by
  apply five_into old le_rfl
  intro i j h
  rw [← anchor_image]
  exact projected5 (e i j h)

theorem six (old : U₅ ≤ lowSpace) (e : Sixth) :
    step g U₅ ≤ highSpace := by
  apply six_into old le_rfl
  intro i j h
  rw [← anchor_image]
  exact projected6 (e i j h)

#print axioms counts
#print axioms five
#print axioms six
end SP03.SymAffine.High
end

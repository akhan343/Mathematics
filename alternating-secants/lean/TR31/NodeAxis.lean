module
public import TR31.NodeWidth

/-! # Splitting an arbitrary mixed shape by removing a designated coordinate -/
@[expose] public section
noncomputable section
namespace TR31.Node
open Orbit exteriorPower
open Module (Basis)
open Binary (support masks)
open Transfer (inside front e inc)
variable {p n x : ℕ} {j : Fin (n+1)} {g : List ℕ} {b : Bool}

lemma erase_lt (j : Fin (n+1)) (h : x < 2^(n+1)) : eraseAxis j x < 2^n := by
  have hj : j.val ≤ n := by omega
  apply Nat.or_lt_two_pow
  · exact (Nat.mod_lt _ (pow_pos (by decide) _)).trans_le (Nat.pow_le_pow_right (by decide) hj)
  · rw [Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
    have he : x/2^(j.val+1) < 2^(n-j.val) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity),← pow_add,show n-j.val+(j.val+1)=n+1 by omega]
      exact h
    apply (Nat.mul_lt_mul_of_pos_right he (pow_pos (by decide) j.val)).trans_eq
    rw [← pow_add,Nat.sub_add_cancel hj]

lemma bit_erase (j : Fin (n+1)) (i : Fin n) (x : ℕ) :
    (eraseAxis j x).testBit i = x.testBit (j.succAbove i) := by
  rw [eraseAxis,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  by_cases hi : i.castSucc < j
  · rw [Fin.succAbove_of_castSucc_lt _ _ hi]
    have : i.val < j.val := hi
    simp [this,not_le_of_gt this]
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hi)]
    have : j.val ≤ i.val := le_of_not_gt hi
    simp [this,not_lt_of_ge this,show j.val+1+(i.val-j.val)=i.val+1 by omega]

lemma support_erase (j : Fin (n+1)) (x : ℕ) :
    support (n+1) x = if x.testBit j then insert j ((support n (eraseAxis j x)).image j.succAbove)
      else (support n (eraseAxis j x)).image j.succAbove := by
  ext i
  cases i using Fin.succAboveCases j with
  | x =>
    have hn : j ∉ (support n (eraseAxis j x)).image j.succAbove := by
      rintro h
      obtain ⟨k,_,hk⟩ := Finset.mem_image.mp h
      exact Fin.succAbove_ne j k hk
    split <;> simp_all [support]
  | p i =>
    have he : j.succAbove i ∈ (support n (eraseAxis j x)).image j.succAbove ↔
        i ∈ support n (eraseAxis j x) := by simp [Finset.mem_image]
    split <;> simp only [Finset.mem_insert,Fin.succAbove_ne,false_or,he] <;>
      simp [support,bit_erase]

lemma valid_part (hv : Binary.Valid (p+1) (n+1) g) (hd : g.Nodup) (j : Fin (n+1)) (b : Bool) :
    Binary.Valid (if b then p else p+1) n (part j b g) ∧ (part j b g).Nodup := by
  constructor
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    obtain ⟨hx,hb⟩ := List.mem_filter.mp hx
    obtain ⟨hl,hc⟩ := hv x hx
    refine ⟨erase_lt j hl,?_⟩
    have hm : j ∉ (support n (eraseAxis j x)).image j.succAbove := by
      intro h
      obtain ⟨k,_,hk⟩ := Finset.mem_image.mp h
      exact Fin.succAbove_ne j k hk
    rw [support_erase j x,beq_iff_eq.mp hb] at hc
    cases b <;> simp [hm,Finset.card_image_of_injective _ Fin.succAbove_right_injective] at hc ⊢
    all_goals exact hc
  · apply List.Nodup.map_on _ (hd.filter _)
    intro x hx y hy hxy
    obtain ⟨hx,hx'⟩ := List.mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := List.mem_filter.mp hy
    apply Binary.support_inj (hv x hx).1 (hv y hy).1
    rw [support_erase j x,support_erase j y,beq_iff_eq.mp hx',beq_iff_eq.mp hy',hxy]

def axisAuto (j : Fin (n+1)) : Auto (n+1) :=
  (Pi.basisFun ℂ _).equiv (Pi.basisFun ℂ _) ((finSuccEquiv' j).trans (finSuccEquiv' 0).symm)

lemma axis_point (j : Fin (n+1)) :
    axisAuto j (Pi.basisFun ℂ _ j) = e n := by
  rw [axisAuto,Basis.equiv_apply,Equiv.trans_apply,finSuccEquiv'_at,finSuccEquiv'_symm_none]
  funext i
  cases i using Fin.cases <;> simp

lemma axis_inc (j : Fin (n+1)) (i : Fin n) :
    axisAuto j (Pi.basisFun ℂ _ (j.succAbove i)) = inc n (Pi.basisFun ℂ _ i) := by
  rw [axisAuto,Basis.equiv_apply,Equiv.trans_apply,finSuccEquiv'_succAbove,
    finSuccEquiv'_symm_some,Fin.succAbove_of_le_castSucc _ _ (Fin.zero_le _)]
  funext k
  cases k using Fin.cases <;> simp [Pi.single_apply]

lemma frame_image {k : ℕ} (I : Rows k n) (j : Fin (n+1)) (i : Fin (n+1)) :
    (∃ l, (j.succAbove ∘ (Set.powersetCard.ofFinEmbEquiv.symm I)) l = i) ↔
    i ∈ I.val.image j.succAbove := by
  rw [Finset.mem_image]
  let f := Set.powersetCard.ofFinEmbEquiv.symm I
  have hf (k) : (∃ l, f l = k) ↔ k ∈ I.val :=
    Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I k
  constructor
  · rintro ⟨l,rfl⟩
    exact ⟨_,(hf _).mp ⟨l,rfl⟩,rfl⟩
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨l,rfl⟩ := (hf k).mpr hk
    exact ⟨l,rfl⟩

lemma axis_left (g : List ℕ) (j : Fin (n+1)) (p : ℕ) :
    (masks p n (part j false g)).map (inside p n) ≤
      move (axisAuto j) (masks p (n+1) g) := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨y,hy,I,hI,rfl⟩
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  obtain ⟨hx,hb⟩ := List.mem_filter.mp hx
  let f := Set.powersetCard.ofFinEmbEquiv.symm I
  have hf (i) : (∃ l, (j.succAbove ∘ f) l=i) ↔ i ∈ support (n+1) x := by
    rw [support_erase j x,beq_iff_eq.mp hb,← hI]
    exact frame_image I j i
  apply Submodule.mem_comap.mpr
  refine ⟨_,Binary.tuple_mem hx hf,?_⟩
  rw [map_apply_ιMulti,Binary.wedgeBasis,basis_apply,ιMulti_family,Transfer.inside_apply]
  apply congrArg (ιMulti ℂ p)
  funext i
  exact axis_inc j (f i)

lemma axis_right (g : List ℕ) (j : Fin (n+1)) (p : ℕ) :
    (masks p n (part j true g)).map (front p n) ≤
      move (axisAuto j) (masks (p+1) (n+1) g) := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨y,hy,I,hI,rfl⟩
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  obtain ⟨hx,hb⟩ := List.mem_filter.mp hx
  let f := Set.powersetCard.ofFinEmbEquiv.symm I
  have hf (i) : (∃ l, Fin.cons j (j.succAbove ∘ f) l=i) ↔ i ∈ support (n+1) x := by
    rw [support_erase j x,beq_iff_eq.mp hb,← hI,Fin.exists_fin_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,frame_image I j,ite_true,Finset.mem_insert,f]
    exact or_congr eq_comm Iff.rfl
  apply Submodule.mem_comap.mpr
  refine ⟨_,Binary.tuple_mem hx hf,?_⟩
  rw [map_apply_ιMulti,Binary.wedgeBasis,basis_apply,ιMulti_family,Transfer.front_apply]
  apply congrArg (ιMulti ℂ (p+1))
  funext i
  cases i using Fin.cases with
  | zero => exact axis_point j
  | succ k => exact axis_inc j (f k)

lemma split_axis (g : List ℕ) (j : Fin (n+1)) (p : ℕ) :
    Splits [masks (p+1) (n+1) g] [masks (p+1) n (part j false g)] [masks p n (part j true g)] :=
  (Splits.single (Approaches.of_le (sup_le (axis_left g j (p+1)) (axis_right g j p)))).transport
    (Preserves.single ⟨axisAuto j,le_rfl⟩) (Preserves.refl _) (Preserves.refl _)

def RunValid (p n : ℕ) (rs : Runs) : Prop :=
  ∀ q ∈ rs, Binary.Valid p n q.1 ∧ q.1.Nodup

lemma split_runs (p n : ℕ) (axes : List ℕ) (rs : Runs) (he : axes.length = rs.length)
    (ha : ∀ j ∈ axes, j < n+1) (hv : RunValid (p+1) (n+1) rs) :
    Splits (rest (p+1) (n+1) rs) (rest (p+1) n (parts false axes rs)) (rest p n (parts true axes rs)) ∧
    RunValid (p+1) n (parts false axes rs) ∧ RunValid p n (parts true axes rs) := by
  induction axes generalizing rs with
  | nil =>
    have he : rs = [] := List.length_eq_zero_iff.mp he.symm
    subst rs
    exact ⟨Splits.nil,by simp [RunValid,parts],by simp [RunValid,parts]⟩
  | cons j axes ih =>
    cases rs with
    | nil => simp at he
    | cons q rs =>
      obtain ⟨g,k⟩ := q
      let i := (⟨j,ha j (by simp)⟩ : Fin (n+1))
      obtain ⟨hs,hl,hr⟩ := ih rs (by simpa using he) (fun y hy => ha y (by simp [hy]))
        (fun y hy => hv y (by simp [hy]))
      obtain ⟨hg,hd⟩ := hv (g,k) List.mem_cons_self
      constructor
      · have hh := ((split_axis g i p).replicate k).append hs
        simpa only [parts,rest,expand,List.zipWith_cons_cons,List.flatMap_cons,List.map_append,
          List.map_replicate,List.flatten_replicate_singleton] using hh
      · simp only [RunValid,parts,List.zipWith_cons_cons,List.forall_mem_cons] at hl hr ⊢
        exact ⟨⟨valid_part hg hd i false,hl⟩,⟨valid_part hg hd i true,hr⟩⟩

#print axioms split_axis
#print axioms split_runs
end TR31.Node

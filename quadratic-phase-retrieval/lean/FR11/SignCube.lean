module
public import FR11.FanPairSign
public import FR11.RotationRank
public import FR11.FanExact

/-! # The binary grading on the seven nontrivial characters of the sign cube -/

@[expose] public section
noncomputable section
namespace FR11.SignCube
open Fan Rotation Module
variable {m : ℕ} {A : Family ℝ 7 m}

def e (i : Fin 7) : Vec 7 := Pi.single i 1

def label (i j : Fin 7) : Fin 8 := ⟨((i.val + 1) ^^^ (j.val + 1)) % 8,Nat.mod_lt _ (by decide)⟩

def Graded (A : Family ℝ 7 m) : Prop :=
  ∃ W : Fin 8 → Submodule ℝ (Vec m), (∑ i, finrank ℝ (W i)) ≤ m ∧
    ∀ i j, B A (e i) (e j) ∈ W (label i j)

theorem disjoint {i j : Fin 7} (h : i ≠ j) (t : ℝ) : e i + t • e j ≠ 0 := by
  intro he
  have := congrFun he i
  simp [e,h] at this

theorem edge_nz (ha : ∀ j, (A j).IsHermitian) (hr : Retrieves A)
    (i j : Fin 7) : B A (e i) (e j) ≠ 0 :=
  nonzero ha hr (by simp [e]) (by simp [e])

theorem positive {W : Submodule ℝ (Vec m)} {a : Vec m} (ha : a ≠ 0) (h : a ∈ W) :
    0 < finrank ℝ W := finrank_pos_iff.mpr
  ⟨⟨⟨a,h⟩,0,fun he => ha (congrArg Subtype.val he)⟩⟩

theorem parallel {W : Submodule ℝ (Vec m)} {a b : Vec m} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a ∈ W) (g : b ∈ W) (hw : finrank ℝ W = 1) :
    ∃ c : ℝ, c ≠ 0 ∧ a = c • b := by
  let v : W := ⟨b,g⟩
  have hv : v ≠ 0 := fun he => hb (congrArg Subtype.val he)
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' v hv).mp hw ⟨a,h⟩
  have eq : a = c • b := congrArg Subtype.val hc.symm
  exact ⟨c,fun h0 => ha (by simpa [h0] using eq),eq⟩

theorem span_bound (ha : ∀ j, (A j).IsHermitian) (hr : Retrieves A)
    {V : Submodule ℝ (Vec m)} (f : Fin 4 → Fin 7) (hf : Function.Injective f)
    (h : ∀ i j, B A (e (f i)) (e (f j)) ∈ V) :
    6 ≤ finrank ℝ V := by
  let U := Submodule.span ℝ (Set.range (e ∘ f))
  have hd : 4 ≤ finrank ℝ U := by
    have hi : LinearIndependent ℝ (e ∘ f) :=
      (Pi.linearIndependent_single_one (Fin 7) ℝ).comp f hf
    simpa only [U,finrank_span_eq_card hi,Fintype.card_fin] using (le_refl 4)
  have he : minimum ℝ 4 = 6 := Fan.exact_power_extra 0
  rw [← he]
  apply restriction_rank ha hr hd
  intro x hx y hy
  change B A x y ∈ V
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      exact h i j
    | zero => rw [map_zero]; exact V.zero_mem
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact V.add_mem h₁ h₂
    | smul _ _ _ h₁ => rw [map_smul]; exact V.smul_mem _ h₁
  | zero => rw [map_zero,LinearMap.zero_apply]; exact V.zero_mem
  | add _ _ _ _ h₁ h₂ => rw [map_add,LinearMap.add_apply]; exact V.add_mem h₁ h₂
  | smul _ _ _ h₁ => rw [map_smul,LinearMap.smul_apply]; exact V.smul_mem _ h₁

theorem sum_bound (U V : Submodule ℝ (Vec m)) :
    finrank ℝ (U ⊔ V : Submodule ℝ (Vec m)) ≤ finrank ℝ U + finrank ℝ V := by
  have := Submodule.finrank_sup_add_finrank_inf_eq U V
  omega

def Plane (f : Fin 4 → Fin 7) (a b c : Fin 8) : Prop :=
  (∀ i j, f i = f j → i = j) ∧
  (∀ i j, label (f i) (f j) ∈ ({0,a,b,c} : Finset (Fin 8))) ∧
  label (f 0) (f 1) = a ∧ label (f 2) (f 3) = a ∧
  label (f 0) (f 2) = b ∧ label (f 1) (f 3) = b ∧
  label (f 0) (f 3) = c ∧ label (f 1) (f 2) = c

theorem plane_bound (ha : ∀ j, (A j).IsHermitian) (hr : Retrieves A)
    (W : Fin 8 → Submodule ℝ (Vec m)) (h : ∀ i j, B A (e i) (e j) ∈ W (label i j))
    (f : Fin 4 → Fin 7) (a b c : Fin 8) (hp : Plane f a b c) :
    6 ≤ finrank ℝ (W 0) + finrank ℝ (W a) + finrank ℝ (W b) + finrank ℝ (W c) ∧
    4 ≤ finrank ℝ (W a) + finrank ℝ (W b) + finrank ℝ (W c) := by
  obtain ⟨hf,hh,h01,h23,h02,h13,h03,h12⟩ := hp
  have hi : Function.Injective f := fun _ _ => hf _ _
  constructor
  · have hb : 6 ≤ finrank ℝ ((W 0 ⊔ W a) ⊔ W b ⊔ W c : Submodule ℝ (Vec m)) := by
      apply span_bound ha hr f hi
      intro i j
      have hg := hh i j
      simp only [Finset.mem_insert,Finset.mem_singleton] at hg
      have hm := h (f i) (f j)
      rcases hg with h'|h'|h'|h' <;> rw [h'] at hm
      · exact (show W 0 ≤ W 0 ⊔ W a ⊔ W b ⊔ W c from le_sup_of_le_left (le_sup_of_le_left le_sup_left)) hm
      · exact (show W a ≤ W 0 ⊔ W a ⊔ W b ⊔ W c from le_sup_of_le_left (le_sup_of_le_left le_sup_right)) hm
      · exact (show W b ≤ W 0 ⊔ W a ⊔ W b ⊔ W c from le_sup_of_le_left le_sup_right) hm
      · exact (show W c ≤ W 0 ⊔ W a ⊔ W b ⊔ W c from le_sup_right) hm
    have := sum_bound (W 0) (W a)
    have := sum_bound (W 0 ⊔ W a) (W b)
    have := sum_bound (W 0 ⊔ W a ⊔ W b) (W c)
    omega
  · have E (i j : Fin 4) (u : Fin 8) (hu : label (f i) (f j) = u) :
        B A (e (f i)) (e (f j)) ∈ W u := hu ▸ h _ _
    have nz (i j : Fin 4) := edge_nz ha hr (f i) (f j)
    have pa := positive (nz 0 1) (E _ _ _ h01)
    have pb := positive (nz 0 2) (E _ _ _ h02)
    have pc := positive (nz 0 3) (E _ _ _ h03)
    by_contra! ht
    obtain ⟨u,_,hu⟩ := parallel (nz 0 1) (nz 2 3) (E _ _ _ h01) (E _ _ _ h23) (by omega)
    obtain ⟨v,hv,hv'⟩ := parallel (nz 0 2) (nz 1 3) (E _ _ _ h02) (E _ _ _ h13) (by omega)
    obtain ⟨w,hw,hw'⟩ := parallel (nz 0 3) (nz 1 2) (E _ _ _ h03) (E _ _ _ h12) (by omega)
    exact opposite_edges ha hr (x := e (f 0)) (y := e (f 1)) (z := e (f 2)) (w := e (f 3))
      (disjoint (hi.ne (by decide))) (disjoint (hi.ne (by decide))) (disjoint (hi.ne (by decide)))
      (disjoint (hi.ne (by decide))) (disjoint (hi.ne (by decide))) (disjoint (hi.ne (by decide)))
      hv hw hu hv' hw'

theorem lower (ha : ∀ j, (A j).IsHermitian) (hr : Retrieves A) (hg : Graded A) : 12 ≤ m := by
  obtain ⟨W,hW,h⟩ := hg
  have h12 := plane_bound ha hr W h ![3,4,5,6] 1 2 3 (by unfold Plane; decide +kernel)
  have h14 := plane_bound ha hr W h ![1,2,5,6] 1 4 5 (by unfold Plane; decide +kernel)
  have h16 := plane_bound ha hr W h ![1,2,3,4] 1 6 7 (by unfold Plane; decide +kernel)
  have h24 := plane_bound ha hr W h ![0,2,4,6] 2 4 6 (by unfold Plane; decide +kernel)
  have h25 := plane_bound ha hr W h ![0,2,3,5] 2 5 7 (by unfold Plane; decide +kernel)
  have h34 := plane_bound ha hr W h ![0,1,4,5] 3 4 7 (by unfold Plane; decide +kernel)
  have h35 := plane_bound ha hr W h ![0,1,3,6] 3 5 6 (by unfold Plane; decide +kernel)
  rw [show (∑ i, finrank ℝ (W i)) = finrank ℝ (W 0) + finrank ℝ (W 1) + finrank ℝ (W 2) + finrank ℝ (W 3) + finrank ℝ (W 4) + finrank ℝ (W 5) + finrank ℝ (W 6) + finrank ℝ (W 7) by
    simp [Fin.sum_univ_succ]; omega] at hW
  omega

#print axioms lower
end FR11.SignCube

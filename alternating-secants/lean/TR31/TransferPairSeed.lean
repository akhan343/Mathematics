module
public import TR31.TransferPair

/-! Complementary two-planes in four coordinates. -/

@[expose] public section
noncomputable section
namespace TR31.Transfer.Pair
open Module exteriorPower
abbrev J := Fin 2 × Fin 2

def point (i l : Fin 2) : Fin 4 := ⟨2*i.val+l.val,by omega⟩
def basis (k : Fin 4) : V 4 := fun j => if j = k then 1 else 0
def seed : Three 2 4 := fun i l => basis (point (if i = 2 then 1 else 0) l)
def cross (z : J) : Fin 2 → Fin 4 := Fin.cons (point 0 z.1) (fun _ => point 1 z.2)
def mixed := Submodule.span ℂ (Set.range fun z => ιMulti ℂ 2 (basis ∘ cross z))

def allCoords : Fin 2 ⊕ J → Fin 2 → Fin 4 := Sum.elim point cross
def del (z : J) := point z.1 ∘ z.2.succAbove
def extend (z : J) : Fin 3 → Fin 4 := Fin.cons
  (point (if z.1 = 0 then 1 else 0) z.2) (point z.1)

def two (M : Matrix (Fin 2) (Fin 2) ℤ) := M 0 0 * M 1 1 - M 0 1 * M 1 0

private theorem check {ι : Type} [DecidableEq ι] {p : ℕ} (F : ι → Fin p → Fin 4)
    (D : Matrix (Fin p) (Fin p) ℤ → ℤ) (hd : ∀ M, D M = M.det)
    (h : ∀ i j, D (.of fun a b => if F i b = F j a then 1 else 0) = if i = j then 1 else 0) :
    LinearIndependent ℂ (fun i => ιMulti ℂ p (basis ∘ F i)) := by
  let g := fun i => alternatingMapToDual ℂ (V 4) p (fun b => LinearMap.proj (F i b))
  have he (i j) : g i (ιMulti ℂ p (basis ∘ F j)) = if i = j then 1 else 0 := by
    unfold g
    rw [alternatingMapToDual_apply_ιMulti]
    have he' := congrArg (Int.castRingHom ℂ) (h i j)
    rw [hd, RingHom.map_det] at he'
    have hm : (Int.castRingHom ℂ).mapMatrix
        (Matrix.of fun a b => if F i b = F j a then 1 else 0) =
        Matrix.of (fun a b => (LinearMap.proj (F i b) : V 4 →ₗ[ℂ] ℂ) ((basis ∘ F j) a)) := by
      ext a b
      simp [basis,RingHom.mapMatrix_apply,apply_ite]
    rw [hm] at he'
    simpa [apply_ite] using he'
  apply LinearIndependent.of_pairwise_dual_eq_zero_one _ g
  · intro i j hij
    rw [he,ite_eq_right hij]
  · intro i
    rw [he,ite_eq_left rfl]

theorem seed_tag (i : Fin 2) : seed (tag i) = basis ∘ point i := by
  fin_cases i <;> rfl

theorem seed_li (i : Fin 3) : LinearIndependent ℂ (seed i) := by
  let t : Fin 2 := if i = 2 then 1 else 0
  apply LinearIndependent.of_pairwise_dual_eq_zero_one _ (fun a => LinearMap.proj (point t a))
  · intro l j h
    change basis (point t j) (point t l) = 0
    exact ite_eq_right (by unfold point; intro he; apply h; apply Fin.ext; simpa using congrArg Fin.val he)
  · intro l
    exact ite_eq_left rfl

theorem seed_mix : finrank ℂ mixed = 4 := by
  unfold mixed
  rw [finrank_span_eq_card (check cross two (fun M => (Matrix.det_fin_two M).symm)
    (by decide +kernel))]
  simp [J]

theorem seed_rad : finrank ℂ (radial seed) = 2 := by
  apply le_antisymm (radial_bound rfl)
  have h : Submodule.span ℂ (Set.range fun i => ιMulti ℂ 2 (basis ∘ point i)) ≤ radial seed := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨tag i,congrArg (ιMulti ℂ 2) (seed_tag i)⟩
  have b := Submodule.finrank_mono h
  simpa [finrank_span_eq_card (check point two (fun M => (Matrix.det_fin_two M).symm)
    (by decide +kernel))] using b

theorem seed_del : finrank ℂ (cofactors seed) = 4 := by
  apply le_antisymm (cofactor_bound rfl)
  have h : Submodule.span ℂ (Set.range fun i => ιMulti ℂ 1 (basis ∘ del i)) ≤ cofactors seed := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,l⟩,rfl⟩
    apply Submodule.subset_span
    refine ⟨(tag i,l),?_⟩
    change ιMulti ℂ 1 (seed (tag i) ∘ l.succAbove) = _
    rw [seed_tag]
    rfl
  have b := Submodule.finrank_mono h
  rw [finrank_span_eq_card (check del (fun M => M 0 0) (fun M => (Matrix.det_fin_one M).symm)
    (by decide +kernel))] at b
  simpa [J] using b

theorem seed_extend : 4 ≤ finrank ℂ (added seed) := by
  have h : Submodule.span ℂ (Set.range fun i => ιMulti ℂ 3 (basis ∘ extend i)) ≤ added seed := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,l⟩,rfl⟩
    apply Submodule.subset_span
    refine ⟨(tag i,basis (extend (i,l) 0)),?_⟩
    apply congrArg (ιMulti ℂ 3)
    funext a
    cases a using Fin.cases with
    | zero => rfl
    | succ j =>
      change seed (tag i) j = _
      rw [seed_tag]
      rfl
  have b := Submodule.finrank_mono h
  rw [finrank_span_eq_card (check extend Small.d3 (fun M => (Matrix.det_fin_three M).symm)
    (by decide +kernel))] at b
  simpa [J] using b

theorem seed_total : 6 ≤ finrank ℂ ↥(radial seed ⊔ mixed) := by
  have h : Submodule.span ℂ (Set.range fun i => ιMulti ℂ 2 (basis ∘ allCoords i)) ≤
      radial seed ⊔ mixed := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    cases i with
    | inl i =>
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨tag i,congrArg (ιMulti ℂ 2) (seed_tag i)⟩)
    | inr j =>
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨j,rfl⟩)
  have b := Submodule.finrank_mono h
  rw [finrank_span_eq_card (check allCoords two (fun M => (Matrix.det_fin_two M).symm)
    (by decide +kernel))] at b
  simpa [J] using b

theorem mixed_right : mixed ≤ wedgeTangent ℂ (seed 2) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,j⟩,rfl⟩
  apply mem_wedgeTangent_of_almost _ _ 0
  intro k hk
  have he : k = 1 := by omega
  subst k
  exact Submodule.subset_span ⟨j,rfl⟩

theorem mixed_left : mixed ≤ wedgeTangent ℂ (seed 0) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,j⟩,rfl⟩
  apply mem_wedgeTangent_of_almost _ _ 1
  intro k hk
  have he : k = 0 := by omega
  subst k
  exact Submodule.subset_span ⟨i,rfl⟩

theorem seed_shared (v) (hv : v ∈ mixed) (hz : v ≠ 0) : Shared seed v := by
  refine ⟨mixed_right hv, Submodule.mem_iSup_of_mem 0 (mixed_left hv),?_⟩
  have h := Submodule.finrank_sup_add_finrank_inf_eq (radial seed) mixed
  rw [seed_mix,seed_rad] at h
  have := seed_total
  intro hh
  have he : 1 ≤ finrank ℂ ↥(radial seed ⊓ mixed) := by
    apply Submodule.one_le_finrank_iff.mpr
    intro he
    have hm : v ∈ radial seed ⊓ mixed := ⟨hh,hv⟩
    rw [he,Submodule.mem_bot] at hm
    exact hz hm
  omega

theorem seed_tan : finrank ℂ (tangent seed) + 4 = 10 := by
  have h : radial seed ⊔ mixed ≤ tangent seed := by
    apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply Submodule.mem_iSup_of_mem i
      exact Submodule.subset_span ⟨(0,seed i 0),congrArg (ιMulti ℂ 2) (Function.update_eq_self 0 _)⟩
    · exact mixed_right.trans (le_iSup (fun i => wedgeTangent ℂ (seed i)) 2)
  have hu := tan_bound rfl seed_li seed_shared
  rw [seed_mix] at hu
  exact le_antisymm hu (Nat.add_le_add (seed_total.trans (Submodule.finrank_mono h)) (le_refl 4))

theorem initial : Pair seed mixed :=
  ⟨by decide,rfl,seed_li,seed_mix,seed_shared,seed_rad,seed_del,seed_extend,seed_tan⟩

#print axioms initial
end TR31.Transfer.Pair

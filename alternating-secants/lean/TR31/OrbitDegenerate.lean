module
public import TR31.OrbitLimit
public import TR31.OrbitCut

/-! # Hyperplane limits for simultaneous transfers in opposite directions -/
@[expose] public section
noncomputable section
namespace TR31.Orbit
open Module exteriorPower
open Transfer (V inside front inc e forget)
variable {α : Type} {p n r s : ℕ}

def dilation (t : ℂ) : V (n+1) →ₗ[ℂ] V (n+1) where
  toFun x i := if i=0 then t*x i else x i
  map_add' x y := by ext i; by_cases h : i=0 <;> simp [h,mul_add]
  map_smul' c x := by ext i; by_cases h : i=0 <;> simp [h,mul_left_comm]

def diag (n : ℕ) (t : ℂ) : Auto (n+1) := by
  by_cases h : t = 0
  · exact LinearEquiv.refl _ _
  · exact {
      toLinearMap := dilation t
      invFun := dilation t⁻¹
      left_inv := by
        intro x
        change dilation t⁻¹ (dilation t x) = x
        ext i
        by_cases hi : i=0 <;> simp [dilation,hi,h]
      right_inv := by
        intro x
        change dilation t (dilation t⁻¹ x) = x
        ext i
        by_cases hi : i=0 <;> simp [dilation,hi,h] }

lemma diag_apply {t : ℂ} (ht : t ≠ 0) (x : V (n+1)) (i) :
    diag n t x i = if i=0 then t*x i else x i := by
  rw [diag,dite_eq_right ht]
  rfl

lemma diag_inside {t : ℂ} (ht : t ≠ 0) (x : Wedge p n) :
    act p (diag n t) (inside p n x) = inside p n x := by
  have h : (diag n t).toLinearMap.comp (inc n) = inc n := by
    ext u i
    cases i using Fin.cases <;> simp [diag_apply ht]
  change ((act p (diag n t)).comp (inside p n)) x = _
  rw [act,inside,← exteriorPower.map_comp,h]

lemma diag_front {t : ℂ} (ht : t ≠ 0) (x : Wedge p n) :
    act (p+1) (diag n t) (front p n x) = t • front p n x := by
  have hu : diag n t (e n) = t • e n := by
    ext i
    cases i using Fin.cases <;> simp [diag_apply ht]
  have hv (v : V n) : diag n t (inc n v) = inc n v := by
    ext i
    cases i using Fin.cases <;> simp [diag_apply ht]
  suffices (act (p+1) (diag n t)).comp (front p n) = t • front p n from
    LinearMap.congr_fun this x
  apply LinearMap.ext_on (ιMulti_span ℂ p (V n))
  rintro _ ⟨u,rfl⟩
  rw [LinearMap.comp_apply,LinearMap.smul_apply,Transfer.front_apply,act,map_apply_ιMulti]
  have he : (diag n t).toLinearMap ∘ Fin.cons (e n) (inc n ∘ u) =
      Fin.cons (t • e n) (inc n ∘ u) := by
    funext i
    cases i using Fin.cases
    · exact hu
    · exact hv _
  rw [he,← Transfer.prepend_apply,← Transfer.prepend_apply,map_smul,LinearMap.smul_apply]

def direct (X : Space (p+1) n) (Y : Space p n) :=
  X.map (inside (p+1) n) ⊔ Y.map (front p n)

lemma direct_full : direct (⊤ : Space (p+1) n) (⊤ : Space p n) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [direct,Transfer.sum_rank,finrank_top,finrank_top]
  simp [exteriorPower.finrank_eq,V,Nat.choose]
  omega

lemma components (x : Wedge (p+1) (n+1)) :
    ∃ y, x = inside (p+1) n (forget (p+1) n x) + front p n y := by
  have hm : x ∈ direct (⊤ : Space (p+1) n) (⊤ : Space p n) := by simp [direct_full]
  obtain ⟨_,⟨u,_,rfl⟩,_,⟨v,_,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hm
  exact ⟨v,by rw [map_add,← LinearMap.comp_apply,Transfer.forget_inside,
    ← LinearMap.comp_apply,Transfer.forget_front,LinearMap.id_apply,LinearMap.zero_apply,add_zero]⟩

variable {X : Space (p+1) n} {Y : Space p n} {U : Space (p+1) (n+1)}

lemma forward_limit (hx : X ≤ U.map (forget (p+1) n)) (hy : Y.map (front p n) ≤ U) :
    Approaches (direct X Y) U := by
  refine ⟨diag n,?_⟩
  intro z hz
  obtain ⟨_,⟨x,hx',rfl⟩,_,⟨y,hy',rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨u,hu,rfl⟩ := hx hx'
  obtain ⟨v,hv⟩ := components u
  refine ⟨_,near_linear (inside (p+1) n (forget (p+1) n u) + front p n y) (front p n v),by simp,?_⟩
  intro t ht
  refine ⟨u + t⁻¹ • front p n y,U.add_mem hu (U.smul_mem _ (hy ⟨_,hy',rfl⟩)),?_⟩
  change act (p+1) (diag n t) _ = _
  have h : act (p+1) (diag n t) u =
      inside (p+1) n (forget (p+1) n u) + t • front p n v := by
    conv => lhs; arg 2; rw [hv]
    rw [map_add,diag_inside ht,diag_front ht]
  rw [map_add,map_smul,h,diag_front ht,inv_smul_smul₀ ht,add_right_comm]

lemma reverse_limit (hx : X.map (inside (p+1) n) ≤ U)
    (hy : ∀ y ∈ Y, ∃ x, inside (p+1) n x + front p n y ∈ U) :
    Approaches (direct X Y) U := by
  refine ⟨fun t => diag n t⁻¹,?_⟩
  intro z hz
  obtain ⟨_,⟨x,hx',rfl⟩,_,⟨y,hy',rfl⟩,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨u,hu⟩ := hy y hy'
  refine ⟨_,near_linear (inside (p+1) n x + front p n y) (inside (p+1) n u),by simp,?_⟩
  intro t ht
  refine ⟨inside (p+1) n x + t • (inside (p+1) n u + front p n y),
    U.add_mem (hx ⟨_,hx',rfl⟩) (U.smul_mem _ hu),?_⟩
  change act (p+1) (diag n t⁻¹) _ = _
  have hi := inv_ne_zero ht
  rw [map_add,map_smul,map_add,diag_inside hi,diag_inside hi,diag_front hi,smul_add,
    smul_inv_smul₀ ht]
  abel

theorem mixed_cut [Fintype α] {M : α → Space (p+1) (n+1)}
    {A : α → Space (p+1) n} {B : α → Space p n}
    (h : ∀ a, Approaches (direct (A a) (B a)) (M a))
    (hx : Good A r) (hy : Good B s) : Good M (r+s) := by
  refine Good.limit ?_ h
  exact cut (fun _ => Transfer.projected_of_inside le_sup_left)
    (fun _ => le_sup_right) hx hy

#print axioms mixed_cut
end TR31.Orbit

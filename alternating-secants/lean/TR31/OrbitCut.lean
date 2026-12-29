module
public import TR31.Orbit
public import TR31.TransferJoin

/-! # Simultaneous orbit ranks under a hyperplane cut in either direction -/
@[expose] public section
noncomputable section
namespace TR31.Orbit
open Module exteriorPower
open Transfer (inside front e inc tail forget)
variable {α : Type} {p n r s : ℕ}

def liftMap (g : Auto n) : Transfer.V (n+1) →ₗ[ℂ] Transfer.V (n+1) where
  toFun x := Fin.cons (x 0) (g (tail n x))
  map_add' x y := by funext j; cases j using Fin.cases <;> simp
  map_smul' t x := by funext j; cases j using Fin.cases <;> simp

@[simp] lemma lift_zero (g : Auto n) (x : Transfer.V (n+1)) : liftMap g x 0 = x 0 := rfl
@[simp] lemma lift_tail (g : Auto n) (x : Transfer.V (n+1)) : tail n (liftMap g x) = g (tail n x) := rfl
@[simp] lemma lift_succ (g : Auto n) (x : Transfer.V (n+1)) (j) :
    liftMap g x (Fin.succ j) = g (tail n x) j := rfl
@[simp] lemma lift_inc (g : Auto n) (x : Transfer.V n) : liftMap g (inc n x) = inc n (g x) := by
  ext j
  cases j using Fin.cases <;> simp
@[simp] lemma lift_e (g : Auto n) : liftMap g (e n) = e n := by
  ext j
  cases j using Fin.cases <;> simp

def lift (g : Auto n) : Auto (n+1) where
  toLinearMap := liftMap g
  invFun := liftMap g.symm
  left_inv x := by
    change liftMap g.symm (liftMap g x) = x
    ext j
    cases j using Fin.cases <;> simp; rfl
  right_inv x := by
    change liftMap g (liftMap g.symm x) = x
    ext j
    cases j using Fin.cases <;> simp; rfl

abbrev act (p : ℕ) (g : Auto n) := exteriorPower.map p g.toLinearMap

lemma forget_lift (g : Auto n) (x : ⋀[ℂ]^p (Transfer.V (n+1))) :
    forget p n (act p (lift g) x) = act p g (forget p n x) := by
  change ((forget p n).comp (act p (lift g))) x = ((act p g).comp (forget p n)) x
  rw [forget,act,act,← exteriorPower.map_comp,← exteriorPower.map_comp]
  rfl

lemma inside_lift (g : Auto n) (x : ⋀[ℂ]^p (Transfer.V n)) :
    act p (lift g) (inside p n x) = inside p n (act p g x) := by
  change ((act p (lift g)).comp (inside p n)) x = ((inside p n).comp (act p g)) x
  rw [inside,act,act,← exteriorPower.map_comp,← exteriorPower.map_comp]
  have h : (lift g).toLinearMap.comp (inc n) = (inc n).comp g.toLinearMap :=
    LinearMap.ext (lift_inc g)
  rw [h]

lemma front_lift (g : Auto n) (x : ⋀[ℂ]^p (Transfer.V n)) :
    act (p+1) (lift g) (front p n x) = front p n (act p g x) := by
  suffices ((act (p+1) (lift g)).comp (front p n)) = ((front p n).comp (act p g)) from
    LinearMap.congr_fun this x
  apply LinearMap.ext_on (ιMulti_span ℂ p (Transfer.V n))
  rintro _ ⟨u,rfl⟩
  rw [LinearMap.comp_apply,LinearMap.comp_apply,Transfer.front_apply,act,act,
    map_apply_ιMulti,map_apply_ιMulti,Transfer.front_apply]
  congr 1
  funext j
  cases j using Fin.cases
  · exact lift_e g
  · exact lift_inc g _

lemma move_front {U : Space (p+1) (n+1)} {Y : Space p n}
    (h : Y.map (front p n) ≤ U) (g : Auto n) :
    (move g Y).map (front p n) ≤ move (lift g) U := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨_,h (Submodule.mem_map_of_mem hx),front_lift g x⟩

lemma move_inside {U : Space p (n+1)} {X : Space p n}
    (h : X.map (inside p n) ≤ U) (g : Auto n) :
    (move g X).map (inside p n) ≤ move (lift g) U := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨_,h (Submodule.mem_map_of_mem hx),inside_lift g x⟩

lemma move_forget {U : Space p (n+1)} {X : Space p n}
    (h : X ≤ U.map (forget p n)) (g : Auto n) :
    move g X ≤ (move (lift g) U).map (forget p n) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,rfl⟩ := h hx
  exact ⟨_,Submodule.mem_map_of_mem hy,forget_lift g y⟩

theorem cut [Fintype α] {M : α → Space (p+1) (n+1)}
    {X : α → Space (p+1) n} {Y : α → Space p n}
    (hX : ∀ a, X a ≤ (M a).map (forget (p+1) n))
    (hY : ∀ a, (Y a).map (front p n) ≤ M a)
    (hx : Good X r) (hy : Good Y s) : Good M (r+s) := by
  obtain ⟨g,hg,hg'⟩ := simultaneous hx hy
  refine ⟨fun a => lift (g a),(Nat.add_le_add hg hg').trans ?_⟩
  exact Transfer.combine _ _ _ (fun a => move_forget (hX a) (g a))
    (fun a => move_front (hY a) (g a))

def strip (p n : ℕ) :=
  let π := (front p n).leftInverse
  π.comp (LinearMap.id - (inside (p+1) n).comp (forget (p+1) n))

lemma strip_inside (x : ⋀[ℂ]^(p+1) (Transfer.V n)) :
    strip p n (inside (p+1) n x) = 0 := by
  have h : forget (p+1) n (inside (p+1) n x) = x := LinearMap.congr_fun Transfer.forget_inside x
  simp [strip,h]

lemma strip_front (x : ⋀[ℂ]^p (Transfer.V n)) :
    strip p n (front p n x) = x := by
  have h : forget (p+1) n (front p n x) = 0 := LinearMap.congr_fun Transfer.forget_front x
  simp only [strip,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,h,map_zero,sub_zero]
  exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr Transfer.front_inj) _

lemma reverse_lower {M : Space (p+1) (n+1)} {X : Space (p+1) n} {Y : Space p n}
    (hX : X.map (inside (p+1) n) ≤ M) (hY : Y ≤ M.map (strip p n)) :
    finrank ℂ X + finrank ℂ Y ≤ finrank ℂ M := by
  have hk : X.map (inside (p+1) n) ≤ M ⊓ LinearMap.ker (strip p n) := by
    refine le_inf hX ?_
    rintro _ ⟨x,_,rfl⟩
    exact LinearMap.mem_ker.mpr (strip_inside x)
  rw [← Transfer.projection_rank M (strip p n),Nat.add_comm,
    (Submodule.equivMapOfInjective _ Transfer.inside_inj X).finrank_eq]
  exact Nat.add_le_add (Submodule.finrank_mono hY) (Submodule.finrank_mono hk)

lemma move_strip {U : Space (p+1) (n+1)} {Y : Space p n}
    (h : ∀ x ∈ Y, ∃ y, inside (p+1) n y + front p n x ∈ U) (g : Auto n) :
    move g Y ≤ (move (lift g) U).map (strip p n) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy⟩ := h x hx
  refine ⟨act (p+1) (lift g) _,Submodule.mem_map_of_mem hy,?_⟩
  rw [map_add,inside_lift,front_lift,map_add,strip_inside,zero_add,strip_front]

theorem reverse_cut [Fintype α] {M : α → Space (p+1) (n+1)}
    {X : α → Space (p+1) n} {Y : α → Space p n}
    (hX : ∀ a, (X a).map (inside (p+1) n) ≤ M a)
    (hY : ∀ a, ∀ x ∈ Y a, ∃ y, inside (p+1) n y + front p n x ∈ M a)
    (hx : Good X r) (hy : Good Y s) : Good M (r+s) := by
  obtain ⟨g,hg,hg'⟩ := simultaneous hx hy
  refine ⟨fun a => lift (g a),(Nat.add_le_add hg hg').trans (reverse_lower ?_ ?_)⟩
  · rw [Span,Submodule.map_iSup]
    exact iSup_mono (fun a => move_inside (hX a) (g a))
  · rw [Span,Span,Submodule.map_iSup]
    exact iSup_mono (fun a => move_strip (hY a) (g a))

#print axioms cut
#print axioms reverse_cut
end TR31.Orbit

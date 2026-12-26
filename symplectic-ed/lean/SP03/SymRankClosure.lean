module
public import SP03.SymCompressSector

/-! A small end to the marked rank computation. Two commuting invariant
multipliers give a stable space with at most 3423 + 220 + 9 generators.
The hypotheses below are row identities in the affine algebra. They allow
dependencies in every spanning list. -/
@[expose] public section
noncomputable section

namespace SP03.SymmetricCut.Compressed.Pencil
open Matrix Module

set_option maxHeartbeats 1800000
variable {K A I : Type} [Field K] [CommRing A] [Algebra K A] {m n : ℕ}
abbrev listSpan (K : Type) [Field K] [Algebra K A] (f : Fin n → A) :=
  Submodule.span K (Set.range f)

theorem list_card (K : Type) [Field K] [Algebra K A] (f : Fin n → A) :
    finrank K (listSpan K f) ≤ n :=
  (finrank_range_le_card (R:=K) f).trans (Fintype.card_fin _).le

theorem in_list (K : Type) [Field K] [Algebra K A] (f : Fin n → A) (i : Fin n) :
    f i ∈ listSpan K f := Submodule.subset_span (Set.mem_range_self i)

theorem list_le {U : Submodule K A} {f : Fin n → A} (h : ∀ i, f i ∈ U) :
    listSpan K f ≤ U := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)

theorem list_finite (K : Type) [Field K] [Algebra K A] (f : Fin n → A) :
    Module.Finite K (listSpan K f) :=
  Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))

/-- Recover a spanning list from a nonsingular square matrix of row combinations. -/
theorem recover_list {W : Submodule K A} {M : Matrix (Fin n) (Fin n) K}
    {p : Fin n → A} (d : M.det ≠ 0) (r : ∀ i, (∑ j, M i j • p j) ∈ W) :
    listSpan K p ≤ W := by
  apply list_le
  intro i
  have v : ∑ l, (M⁻¹ i l) • ∑ j, M l j • p j ∈ W :=
    Submodule.sum_mem _ fun l _ => W.smul_mem _ (r l)
  simp_rw [Finset.smul_sum,smul_smul] at v
  rw [Finset.sum_comm] at v
  simp_rw [← Finset.sum_smul,← Matrix.mul_apply,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr d)] at v
  simpa [Matrix.one_apply,ite_smul] using v

/-- X contains the first products modulo U. N contains, in its first m
rows, the second products on vectors whose first products lie in U.
Its last n rows come from vectors whose first products reduce by the first m. -/
structure ClosingRows (U : Submodule K A) (g : I → A) (x y : A)
    (X N : Matrix (Fin (m+n)) (Fin (m+n)) K) where
  p : Fin (m+n) → A
  u : Fin (m+n) → A
  v : Fin m → A
  t : Fin n → A
  cover : step g U ≤ U ⊔ listSpan K p
  first : ∀ a ∈ U, x*a ∈ U ⊔ listSpan K p
  second : ∀ a ∈ U, y*a ∈ U ⊔ listSpan K p
  u_mem : ∀ i, u i ∈ U
  v_mem : ∀ i, v i ∈ U
  t_mem : ∀ i, t i ∈ U
  low : ∀ i, x * v i ∈ U
  mid : ∀ i, x * t i ∈ U ⊔ listSpan K (fun j => y * v j)
  left : ∀ i, x * u i - ∑ j, X i j • p j ∈ U
  right : ∀ i, y * Fin.append v t i - ∑ j, N i j • p j ∈ U

variable {U : Submodule K A} {g : I → A} {x y : A}
    {X N : Matrix (Fin (m+n)) (Fin (m+n)) K}

/-- The bound is on the entire invariant module, even if the coordinate
algebra has nilpotents. No independence of the reduced words is required. -/
theorem close_rows (r : ClosingRows (m:=m) (n:=n) U g x y X N)
    (a : X.det ≠ 0) (b : N.det ≠ 0) [Module.Finite K U] :
    ∃ W : Submodule K A, Module.Finite K W ∧ hull g U ≤ W ∧
      finrank K W ≤ finrank K U + (m+n) + n := by
  let V := U ⊔ listSpan K r.p
  let h : Fin n → A := fun j => x * (y * r.t j)
  let W := V ⊔ listSpan K h
  have uv : U ≤ V := le_sup_left
  have vw : V ≤ W := le_sup_left
  let s : Unit → A := fun _ => x
  have f : V ≤ step s U := by
    refine sup_le le_sup_left (recover_list a fun i => ?_)
    have q : x * r.u i ∈ step s U := Submodule.mem_sup_right
      (le_iSup (fun j : Unit => U.map (LinearMap.mulLeft K (s j))) () ⟨r.u i,r.u_mem i,rfl⟩)
    exact (step s U).sub_mem_iff_right q |>.mp (Submodule.mem_sup_left (r.left i))
  have transfer (v : Submodule K A) (d : A) (left : ∀ z ∈ U, d*z ∈ v)
      (right : ∀ i, d*(y*Fin.append r.v r.t i) ∈ v) : ∀ z ∈ V, d*z ∈ v := by
    change V ≤ v.comap (LinearMap.mulLeft K d)
    have l : U ≤ v.comap (LinearMap.mulLeft K d) := fun _ e => left _ e
    refine sup_le l (recover_list b fun i => ?_)
    exact (v.comap (LinearMap.mulLeft K d)).sub_mem_iff_right (right i) |>.mp (l (r.right i))
  have xl (i) : x * (y * r.v i) ∈ V := by
    rw [mul_left_comm]
    exact r.second _ (r.low i)
  have xv : ∀ z ∈ V, x*z ∈ W := by
    apply transfer W x (fun z e => vw (r.first z e))
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact vw (xl j)
    · rw [Fin.append_right]; exact Submodule.mem_sup_right (in_list K h j)
  have yv : ∀ z ∈ V, y*z ∈ W := by
    intro z hz
    have k : step s U ≤ W.comap (LinearMap.mulLeft K y) := by
      refine sup_le (fun z e => vw (r.second _ e)) (iSup_le ?_)
      rintro _ _ ⟨t,ht,rfl⟩
      change y * (x*t) ∈ W
      rw [mul_left_comm]
      exact xv _ (r.second t ht)
    exact k (f hz)
  have i : U ⊔ listSpan K (fun j => y*r.v j) ≤ V.comap (LinearMap.mulLeft K x) :=
    sup_le (fun z e => r.first z e) (list_le xl)
  have z : stable s W := by
    intro j
    change W ≤ W.comap (LinearMap.mulLeft K x)
    refine sup_le (fun z e => xv z e) (list_le fun l => ?_)
    change x * (x * (y * r.t l)) ∈ W
    rw [mul_left_comm x y, mul_left_comm x y]
    exact yv _ (i (r.mid l))
  let := list_finite K r.p
  let := list_finite K h
  have : Module.Finite K V := by unfold V; infer_instance
  have : Module.Finite K W := by unfold W; infer_instance
  refine ⟨W,inferInstance,pencil_stop (r.cover.trans f) (uv.trans vw) z,?_⟩
  have e₁ : finrank K V ≤ finrank K U + (m+n) :=
    (Nat.le_add_right _ _).trans ((U.finrank_sup_add_finrank_inf_eq (listSpan K r.p)).le.trans
      (Nat.add_le_add_left (list_card K r.p) _))
  exact (Nat.le_add_right _ _).trans ((V.finrank_sup_add_finrank_inf_eq (listSpan K h)).le.trans
    (Nat.add_le_add e₁ (list_card K h)))

#print axioms close_rows
end SP03.SymmetricCut.Compressed.Pencil
end

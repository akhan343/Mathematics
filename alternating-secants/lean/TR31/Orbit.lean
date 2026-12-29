module
public import TR31.StationaryExterior
public import TR31.TransferLinear

/-!
# General translates of a finite list of subspaces in exterior powers

Use a new label for each subspace. The same list of changes of basis
simultaneously attains maximum rank for two lists, possibly in different
exterior degrees. Free lines can be set aside and then added back.
-/
@[expose] public section
noncomputable section
namespace TR31.Orbit
open Transfer (V)
open Module Stationary Stationary.Polynomial Stationary.Exterior MvPolynomial

variable {α : Type} {p q n : ℕ}

abbrev Space (p n : ℕ) := Submodule ℂ (⋀[ℂ]^p (Transfer.V n))
abbrev Auto (n : ℕ) := Transfer.V n ≃ₗ[ℂ] Transfer.V n
def move (g : Auto n) (S : Space p n) : Space p n :=
  S.map (exteriorPower.map p g.toLinearMap)
def Span (S : α → Space p n) (g : α → Auto n) : Space p n := ⨆ a, move (g a) (S a)
def Good (S : α → Space p n) (r : ℕ) : Prop := ∃ g, r ≤ finrank ℂ (Span S g)

theorem Good.mono {S : α → Space p n} {r t : ℕ} (h : Good S r) (ht : t ≤ r) :
    Good S t := by
  obtain ⟨g,hg⟩ := h
  exact ⟨g,ht.trans hg⟩

theorem move_trans (S : Space p n) (g h : Auto n) :
    move h (move g S) = move (g.trans h) S := by
  rw [move,move,move,← Submodule.map_comp,← exteriorPower.map_comp]
  rfl

@[simp] theorem move_one (S : Space p n) :
    move (LinearEquiv.refl ℂ (Transfer.V n)) S = S := by
  simp [move,exteriorPower.map_id]

theorem Good.moved {S : α → Space p n} {r : ℕ} {h : α → Auto n}
    (hg : Good (fun i => move (h i) (S i)) r) : Good S r := by
  obtain ⟨g,hg⟩ := hg
  have he : Span (fun i => move (h i) (S i)) g = Span S (fun i => (h i).trans (g i)) :=
    iSup_congr (fun i => move_trans (S i) (h i) (g i))
  rw [he] at hg
  exact ⟨_,hg⟩

theorem basis_span (S : Space p n) :
    ∃ b : Rows p n → Stationary.Exterior.V p n ℂ,
      Submodule.span ℂ (Set.range b) = S.map (coord ℂ p n).toLinearMap := by
  let U := S.map (coord ℂ p n).toLinearMap
  obtain ⟨Q,h⟩ := U.exists_isCompl
  let b := Pi.basisFun ℂ (Rows p n)
  refine ⟨(U.projection Q h) ∘ b,?_⟩
  rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top,Submodule.range_projection]

def columns (S : α → Space p n) (a : α) := (basis_span (S a)).choose

lemma columns_span (S : α → Space p n) (a : α) :
    source (columns S) a = (S a).map (coord ℂ p n).toLinearMap :=
  (basis_span (S a)).choose_spec

lemma columns_width (S : α → Space p n) (a : α) :
    width (columns S) a = finrank ℂ (S a) := by
  rw [width,columns_span,LinearEquiv.finrank_map_eq]

variable [Fintype α] [DecidableEq α]

def labels (α : Type) [Fintype α] [DecidableEq α] : Samples α :=
  Finset.univ.image fun a => (a,0)

lemma mem_labels (a : α) : (a,0) ∈ labels α := Finset.mem_image_of_mem _ (Finset.mem_univ a)

abbrev inputs (α : Type) (n : ℕ) := Vars α (Index n)

def fromMatrices (u : inputs α n → ℂ) (a : α) :=
  matrix (Function.curry u (a,0))

theorem rank_agrees (S : α → Space p n) (u : inputs α n → ℂ) (g : α → Auto n)
    (hg : ∀ a, (fromMatrices u a).mulVecLin = (g a).toLinearMap) :
    Stationary.rank (realized (system (columns S)) (Function.curry u)) (labels α) =
      finrank ℂ (Span S g) := by
  rw [realized_eq,Stationary.rank,labels,Finset.sup_image,Finset.sup_univ_eq_iSup]
  conv => rhs; rw [← (coord ℂ p n).finrank_map_eq (Span S g),Span,Submodule.map_iSup]
  apply congrArg (fun X : Submodule ℂ (Stationary.Exterior.V p n ℂ) => finrank ℂ X)
  apply iSup_congr
  intro a
  change (source (columns S) a).map (action p (fromMatrices u a)) =
    (move (g a) (S a)).map (coord ℂ p n).toLinearMap
  rw [columns_span,move,← Submodule.map_comp,← Submodule.map_comp]
  congr 1
  ext v
  simp [action,hg]

def P (S : α → Space p n) := system (columns S)
def best (S : α → Space p n) :=
  Stationary.rank (generic (P S)) (labels α)

lemma le_best {S : α → Space p n} {r : ℕ} (h : Good S r) : r ≤ best S := by
  obtain ⟨g,hg⟩ := h
  let u : inputs α n → ℂ := fun x => point (LinearMap.toMatrix' (g x.1.1).toLinearMap) x.2
  have he (a : α) : (fromMatrices u a).mulVecLin = (g a).toLinearMap := by
    apply LinearMap.ext
    intro x
    exact LinearMap.toMatrix'_mulVec (g a).toLinearMap x
  apply hg.trans
  rw [← rank_agrees S u g he]
  exact Polynomial.rank_le _ _ _

lemma open_rank (S : α → Space p n) :
    ∃ f : MvPolynomial (inputs α n) ℂ, f ≠ 0 ∧ ∀ u, eval u f ≠ 0 →
      Stationary.rank (realized (P S) (Function.curry u)) (labels α) = best S := by
  let M := joint (P S) (labels α)
  let g := algebraMap (Polynomial.Ring α (Index n) ℂ) (FieldOf α (Index n) ℂ)
  obtain ⟨r,c,h⟩ := exists_minor_of_rank (M.map g)
  rw [← g.map_det_submatrix] at h
  refine ⟨(M.submatrix r c).det,fun hz => h (by rw [hz,map_zero]),?_⟩
  intro u hu
  refine le_antisymm (Polynomial.rank_le _ _ _) ?_
  rw [best,rank_generic,rank_realized,(show Function.uncurry (Function.curry u) = u from rfl)]
  rw [(eval u).map_det_submatrix] at hu
  change (M.map g).rank ≤ (M.map (eval u)).rank
  simpa only [Matrix.rank_of_det_ne_zero hu,Fintype.card_fin] using
    (M.map (eval u)).rank_submatrix_le r c

theorem shared_best (S : α → Space p n) (T : α → Space q n) :
    ∃ g : α → Auto n, finrank ℂ (Span S g) = best S ∧ finrank ℂ (Span T g) = best T := by
  obtain ⟨f,hf,hr⟩ := open_rank S
  obtain ⟨f',hf',hr'⟩ := open_rank T
  obtain ⟨u,hu,hi⟩ := Stationary.Exterior.simultaneous (mul_ne_zero hf hf')
    (invertibility_ne (labels α) n ℂ)
  rw [map_mul,mul_ne_zero_iff] at hu
  rw [invertible_at,Finset.prod_ne_zero_iff] at hi
  have hb (a : α) : Function.Bijective (fromMatrices u a).mulVecLin := by
    have h : Function.Injective (fromMatrices u a).mulVecLin :=
      Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr (hi _ (mem_labels a))))
    exact ⟨h,LinearMap.injective_iff_surjective.mp h⟩
  let g : α → Auto n := fun a => LinearEquiv.ofBijective _ (hb a)
  have he (a : α) : (fromMatrices u a).mulVecLin = (g a).toLinearMap := rfl
  exact ⟨g,(rank_agrees S u g he).symm.trans (hr u hu.1),
    (rank_agrees T u g he).symm.trans (hr' u hu.2)⟩

omit [DecidableEq α] in
theorem simultaneous {S : α → Space p n} {T : α → Space q n} {r s : ℕ}
    (hs : Good S r) (ht : Good T s) :
    ∃ g : α → Auto n, r ≤ finrank ℂ (Span S g) ∧ s ≤ finrank ℂ (Span T g) := by
  classical
  obtain ⟨g,hg,hg'⟩ := shared_best S T
  exact ⟨g,(le_best hs).trans_eq hg.symm,(le_best ht).trans_eq hg'.symm⟩

#print axioms simultaneous

open Transfer (inside front)

/-- Both subspaces occur as pure summands. -/
def Pure (M : Space (p+1) (n+1)) (u v : ℕ) : Prop :=
  ∃ X : Space (p+1) n, ∃ Y : Space p n,
    X.map (inside (p+1) n) ≤ M ∧ Y.map (front p n) ≤ M ∧
    finrank ℂ X = u ∧ finrank ℂ Y = v

/-- First component in the kernel, second component in the image. -/
def Reverse (M : Space (p+1) (n+1)) (u v : ℕ) : Prop :=
  ∃ X : Space (p+1) n, ∃ Y : Space p n,
    X.map (inside (p+1) n) ≤ M ∧ (∀ x ∈ Y, ∃ y, inside (p+1) n y + front p n x ∈ M) ∧
    finrank ℂ X = u ∧ finrank ℂ Y = v

lemma Pure.reverse {M : Space (p+1) (n+1)} {u v : ℕ} (h : Pure M u v) :
    Reverse M u v := by
  obtain ⟨X,Y,hX,hY,hu,hv⟩ := h
  exact ⟨X,Y,hX,fun x hx => ⟨0,by rw [map_zero,zero_add]; exact hY ⟨_,hx,rfl⟩⟩,hu,hv⟩

/-- The four single splits and the two-star transfer needed at the second cut.
The ambient dimension is n+1, exterior degree p+1, codimension b. -/
structure Standard (b : ℕ) (U S : Space (p+1) (n+1)) : Prop where
  x : ∃ g, Pure (move g U) ((p+1)*(b-1)+1) (p+1)
  y : ∃ g, Pure (move g U) b (p*b+1)
  z : ∃ g, Pure (move g S) b 1
  w : ∃ g, Pure (move g S) 0 (b+1)
  t : ∃ g h, Reverse (move g S ⊔ move h S) 1 (2*b+1)

/-- First component in the image, second component in the kernel. -/
def Forward (M : Space (p+1) (n+1)) (u v : ℕ) : Prop :=
  ∃ X : Space (p+1) n, ∃ Y : Space p n,
    X ≤ M.map (Transfer.forget (p+1) n) ∧ Y.map (front p n) ≤ M ∧
    finrank ℂ X = u ∧ finrank ℂ Y = v

/-- Opposite second cut, without invoking exterior duality. Here a
is the codimension, p+1 is the actual exterior degree. -/
structure CoStandard (a : ℕ) (U B : Space (p+1) (n+1)) : Prop where
  x : ∃ g, Pure (move g U) a (a*p+1)
  y : ∃ g, Pure (move g U) ((a-1)*(p+1)+1) (p+1)
  z : ∃ g, Pure (move g B) 1 (p+1)
  w : ∃ g, Pure (move g B) (p+1+1) 0
  t : ∃ g h, Forward (move g B ⊔ move h B) (2*(p+1)+1) 1

def three (A B h : ℕ) (U S H : Space p n) : Fin A ⊕ Fin B ⊕ Fin h → Space p n :=
  Sum.elim (fun _ => U) (Sum.elim (fun _ => S) (fun _ => H))

end TR31.Orbit

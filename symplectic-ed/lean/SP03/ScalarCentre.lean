module
public import SP03.ScalarOriginal

/-! The certificate in a possibly reducible univariate algebra.
The auxiliary matrix enters linearly and only tests exact rank. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Polynomial
variable {m r : ℕ} {p : Polynomial (DataField m)} {U : ComplexMat m}

def packed (p : Polynomial (DataField m)) (D : Mat m (AdjoinRoot p)) :
    PairVars m → AdjoinRoot p :=
  Sum.elim (coordinates p) fun i => D i.1 i.2

def CentreCheck (m r : ℕ) (p : Polynomial (DataField m)) : Prop :=
  0 < p.natDegree ∧ p.Separable ∧ ∃ D : Mat m (AdjoinRoot p),
    (∀ b ∈ centreRows (genericMatrix m) r, MvPolynomial.aeval (packed p D) b=0) ∧
    MvPolynomial.aeval (packed p D) (centreValue (genericMatrix m))=AdjoinRoot.root p

section
variable [Algebra (DataField m) ℂ] {t : ℂ}
local notation "φ" => algebraMap (DataField m) ℂ

theorem read_packed (g : ∀ i, φ (dataVar m i)=flat U i)
    (e : p.eval₂ φ t=0) (Z : ComplexMat m)
    (k : ∀ i, AdjoinRoot.lift φ _ e (coordinates p i)=flat Z i)
    (D : Mat m (AdjoinRoot p)) (r : ℕ) :
    ((∀ b ∈ centreRows (genericMatrix m) r,
       AdjoinRoot.lift φ _ e (MvPolynomial.aeval (packed p D) b)=0) ∧
       AdjoinRoot.lift φ _ e (MvPolynomial.aeval (packed p D)
         (centreValue (genericMatrix m)))=t) ↔
    rankTest r U Z ((AdjoinRoot.lift φ _ e).mapMatrix D) ∧ value U Z=t := by
  let f := AdjoinRoot.lift φ _ e
  let x : PairVars m → ℂ := Sum.elim (flat Z) (flat (f.mapMatrix D))
  have u : ∀ i, f (packed p D i)=x i := by
    rintro (i|i)
    · exact k i
    · rfl
  have n : (φ).mapMatrix (genericMatrix m)=U := Matrix.ext fun i j => g (i,j)
  have eval (b : PairPoly m (DataField m)) :
      AdjoinRoot.lift φ _ e (MvPolynomial.aeval (packed p D) b)=MvPolynomial.aeval x b := by
    rw [lift_substitution φ e _ _ u,← MvPolynomial.eval₂_eq_eval_map]
    rfl
  have w := zero_iff (genericMatrix m) r x
  rw [MvPolynomial.zeroLocus_span,Set.mem_ofPred_eq,n] at w
  simp only [eval,centreValue_eval,n]
  exact and_congr w Iff.rfl

theorem all_root_values (g : ∀ i, φ (dataVar m i)=flat U i)
    (h : CentreCheck m r p) (e : (p.map φ).IsRoot t) :
    ∃ z : Centre U r, value U z.val=t := by
  rw [Polynomial.IsRoot.def,eval_map] at e
  obtain ⟨_,_,D,u,v⟩ := h
  let Z : ComplexMat m := of fun i j => AdjoinRoot.lift φ _ e (coordinates p (i,j))
  obtain ⟨⟨c,l⟩,w⟩ := (read_packed g e Z (fun _ => rfl) D r).mp
    ⟨fun b hb => by rw [u b hb,map_zero],by rw [v,AdjoinRoot.lift_root]⟩
  exact ⟨⟨Z,c,(exact_rank _ _).mpr ⟨_,l⟩⟩,w⟩

theorem bijection_of_roots (a : AlgebraicIndependent ℚ (flat U))
    (g : ∀ i, φ (dataVar m i)=flat U i) (hp : 0 < p.natDegree)
    (hit : ∀ t, (p.map φ).IsRoot t → ∃ z : Centre U r, value U z.val=t) :
    ∀ t, (p.map φ).IsRoot t ↔ ∃! z : Centre U r, value U z.val=t := by
  have pos : 0 < (p.map φ).natDegree := by rw [natDegree_map]; exact hp
  obtain ⟨s,n⟩ := IsAlgClosed.exists_root (p.map φ) (ne_of_gt (natDegree_pos_iff_degree_pos.mp pos))
  obtain ⟨z,w⟩ := hit _ n
  have l := (relation_at_one a g z.property.1 z.property.2 p).mpr (w.symm ▸ n)
  intro t
  constructor
  · intro e
    obtain ⟨y,k⟩ := hit _ e
    exact ⟨y,k,fun b u => Subtype.ext (centre_value_injective a b.property.1
      y.property.1 (u.trans k.symm))⟩
  · rintro ⟨b,rfl,_⟩
    exact (relation_at_one a g b.property.1 b.property.2 p).mp l

theorem scalar_bijection (a : AlgebraicIndependent ℚ (flat U))
    (g : ∀ i, φ (dataVar m i)=flat U i) (h : CentreCheck m r p) :
    ∀ t, (p.map φ).IsRoot t ↔ ∃! z : Centre U r, value U z.val=t :=
  bijection_of_roots a g h.1 (fun _ => all_root_values g h)

end

theorem count_of_roots {V : ComplexMat m} {φ : DataField m →+* ℂ}
    (a : AlgebraicIndependent ℚ (flat V)) (h : 0 < p.natDegree) (s : p.Separable)
    (q : ∀ t, (p.map φ).IsRoot t ↔ ∃! z : Centre V r, value V z.val=t) :
    centreCount m r=p.natDegree := by
  classical
  obtain ⟨b⟩ := centre_spec a r
  let v := fun i => value V (b.symm i).val
  have inj : Function.Injective v := fun i j t => b.symm.injective
    (Subtype.ext (centre_value_injective a (b.symm i).property.1 (b.symm j).property.1 t))
  have ne : (p.map φ) ≠ 0 := Polynomial.map_ne_zero (ne_zero_of_natDegree_gt h)
  have eq : Finset.univ.image v=(p.map φ).roots.toFinset := by
    ext t
    rw [Finset.mem_image,Multiset.mem_toFinset,mem_roots ne]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact (q _).mpr ⟨b.symm i,rfl,fun y k => Subtype.ext (centre_value_injective a
        y.property.1 (b.symm i).property.1 k)⟩
    · intro k
      obtain ⟨y,e,_⟩ := (q _).mp k
      exact ⟨b y,Finset.mem_univ _,by simpa [v] using e⟩
  have nd := (nodup_roots_iff_of_splits ne (IsAlgClosed.splits _)).mpr s.map
  have count := congrArg Finset.card eq
  rwa [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin,
    Multiset.toFinset_card_of_nodup nd,← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    natDegree_map] at count

theorem centre_sound (h : CentreCheck m r p) : centreCount m r=p.natDegree := by
  obtain ⟨V,a,_⟩ := witnesses m
  obtain ⟨φ,g⟩ := embed_data a
  let := φ.toAlgebra
  exact count_of_roots a h.1 h.2.1 (scalar_bijection a g h)

end SP03.Series
end

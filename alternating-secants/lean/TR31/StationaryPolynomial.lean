module
public import TR31.Stationary
public import TR31.JacobianRank
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.RingTheory.Localization.Integer

/-!
# Simultaneously generic polynomial families of subspaces

Use distinct parameter variables for every label. Any finite selection
has the largest attainable rank over the ground field. After clearing
denominators a test vector involves only finitely many labels, so we
can move a prescribed profile off its support. No uncountability
assumption or choice of transcendental numerical parameters is needed.
-/
@[expose] public section
noncomputable section
namespace TR31.Stationary.Polynomial
open MvPolynomial Module

variable {ι ρ κ σ K : Type} [Field K]

abbrev System (ι ρ κ σ K : Type) [Field K] := ι → Matrix ρ κ (MvPolynomial σ K)
abbrev Vars (ι σ : Type) := Label ι × σ
abbrev Ring (ι σ K : Type) [Field K] := MvPolynomial (Vars ι σ) K
abbrev FieldOf (ι σ K : Type) [Field K] := FractionRing (Ring ι σ K)

def chart (P : System ι ρ κ σ K) (i : ι) (u : σ → K) :=
  Submodule.span K (Set.range ((P i).map (eval u)).col)

def realized (P : System ι ρ κ σ K) (u : Label ι → σ → K) : Family ι K (ρ → K) :=
  fun a => chart P a.1 (u a)

def block (P : System ι ρ κ σ K) (a : Label ι) : Matrix ρ κ (Ring ι σ K) :=
  (P a.1).map (rename (Prod.mk a))

def generic (P : System ι ρ κ σ K) : Family ι (FieldOf ι σ K) (ρ → FieldOf ι σ K) :=
  fun a => Submodule.span _ (Set.range
    ((block P a).map (algebraMap _ (FieldOf ι σ K))).col)

def joint (P : System ι ρ κ σ K) (S : Samples ι) :
    Matrix ρ (↥S × κ) (Ring ι σ K) :=
  .of fun i j => block P j.1.val i j.2

variable (P : System ι ρ κ σ K)

lemma joint_span {L : Type} [Field L] (f : Ring ι σ K →+* L) (S : Samples ι) :
    Submodule.span L (Set.range ((joint P S).map f).col) =
    S.sup (fun a => Submodule.span L (Set.range ((block P a).map f).col)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨⟨a,ha⟩,j⟩,rfl⟩
    apply (Finset.le_sup (f:=fun a =>
      Submodule.span L (Set.range ((block P a).map f).col)) ha)
    exact Submodule.subset_span ⟨j,rfl⟩
  · apply Finset.sup_le
    intro a ha
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨(⟨a,ha⟩,j),rfl⟩

lemma realize_span (u : Label ι → σ → K) (S : Samples ι) :
    Submodule.span K (Set.range ((joint P S).map (eval (Function.uncurry u))).col) =
    S.sup (realized P u) := by
  rw [joint_span]
  apply Finset.sup_congr rfl
  intro a _
  have h : (block P a).map (eval (Function.uncurry u)) = (P a.1).map (eval (u a)) := by
    ext i j
    simp [block,eval_rename,Function.comp_def]
  rw [h]
  rfl


lemma rank_generic (S : Samples ι) :
    rank (generic P) S = ((joint P S).map (algebraMap _ (FieldOf ι σ K))).rank := by
  rw [← Matrix.finrank_span_range_col,joint_span]
  rfl

lemma rank_realized (u : Label ι → σ → K) (S : Samples ι) :
    rank (realized P u) S = ((joint P S).map (eval (Function.uncurry u))).rank := by
  rw [← Matrix.finrank_span_range_col,realize_span]
  rfl

variable [Fintype ρ] [Fintype κ]

lemma rank_le (u : Label ι → σ → K) (S : Samples ι) :
    rank (realized P u) S ≤ rank (generic P) S := by
  rw [rank_realized,rank_generic]
  exact rank_map_le_of_injective _ _ _ (IsFractionRing.injective _ _)

variable [Infinite K]

lemma rank_max (S : Samples ι) :
    ∃ u, rank (realized P u) S = rank (generic P) S := by
  obtain ⟨u,h⟩ := exists_rank_eval_eq (joint P S)
  refine ⟨Function.curry u,?_⟩
  rw [rank_realized,rank_generic]
  exact h

variable [DecidableEq ι]

omit [Infinite K] [Fintype ρ] [Fintype κ] in
lemma transport {S T : Samples ι} (h : profile S = profile T) (u : Label ι → σ → K) :
    ∃ v, S.sup (realized P u) ≤ T.sup (realized P v) := by
  let B (S : Samples ι) (i : ι) := S.filter (fun a => a.1 = i)
  let e (i : ι) : ↥(B S i) ≃ ↥(B T i) := Finset.equivOfCardEq (congrFun h i)
  let v (a : Label ι) := if ha : a ∈ T then
    u ((e a.1).symm ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩).val else u a
  refine ⟨v,Finset.sup_le ?_⟩
  intro a ha
  let b := e a.1 ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  have hb : b.val ∈ T ∧ b.val.1 = a.1 := Finset.mem_filter.mp b.property
  have hv : v b.val = u a := by
    unfold v
    rw [dite_eq_left hb.1]
    have hh : ∀ (i : ι) (he : b.val.1 = i),
        u ((e i).symm ⟨b.val,Finset.mem_filter.mpr ⟨hb.1,he⟩⟩).val = u a := by
      intro i hi
      have : i = a.1 := hi.symm.trans hb.2
      cases this.symm
      change u ((e a.1).symm b).val = u a
      simp [b]
    exact hh _ rfl
  have he : realized P v b.val = realized P u a := by simp [realized,hb.2,hv]
  rw [← he]
  exact Finset.le_sup hb.1

lemma uniform {S T : Samples ι} (h : profile S = profile T) :
    rank (generic P) S = rank (generic P) T := by
  suffices ∀ A B : Samples ι, profile A = profile B →
      rank (generic P) A ≤ rank (generic P) B from
    le_antisymm (this _ _ h) (this _ _ h.symm)
  intro A B hAB
  obtain ⟨u,hu⟩ := rank_max P A
  obtain ⟨v,hv⟩ := transport P hAB u
  rw [← hu]
  exact le_trans (Submodule.finrank_mono hv) (rank_le P v B)

omit [Infinite K] [Fintype ρ] [Fintype κ] [DecidableEq ι] in
lemma singleton_rank {i : ι} {a : Label ι} (hi : a.1 = i)
    (u : Label ι → σ → K) : rank (realized P u) {a} = ((P i).map (eval (u a))).rank := by
  rw [rank,Finset.sup_singleton,realized,chart,hi,Matrix.finrank_span_range_col]

omit [DecidableEq ι] in
lemma dimension (a : Label ι) (d : ι → ℕ)
    (hd : ∀ i, IsGreatest (Set.range fun u => ((P i).map (eval u)).rank) (d i)) :
    finrank (FieldOf ι σ K) (generic P a) = d a.1 := by
  have hg : finrank (FieldOf ι σ K) (generic P a) = rank (generic P) {a} := by rw [rank,Finset.sup_singleton]
  rw [hg]
  obtain ⟨u,hu⟩ := rank_max P {a}
  rw [singleton_rank P rfl] at hu
  apply le_antisymm
  · rw [← hu]
    exact (hd _).2 ⟨u a,rfl⟩
  · obtain ⟨v,hv⟩ := (hd a.1).1
    have h := rank_le P (fun _ => v) {a}
    rw [singleton_rank P rfl] at h
    exact hv ▸ h

section Vector

omit [Infinite K] [DecidableEq ι] in
/-- In a rank-preserving specialization, any polynomial column in the
generic column space still belongs to the specialized column space. -/
lemma specialize_column {τ : Type} (A : Matrix ρ κ (MvPolynomial τ K))
    (w : ρ → MvPolynomial τ K) (u : τ → K)
    (h : (A.map (eval u)).rank =
      (A.map (algebraMap _ (FractionRing (MvPolynomial τ K)))).rank)
    (hw : (algebraMap _ (FractionRing (MvPolynomial τ K))) ∘ w ∈
      Submodule.span (FractionRing (MvPolynomial τ K)) (Set.range (A.map (algebraMap _ (FractionRing (MvPolynomial τ K)))).col)) :
    eval u ∘ w ∈ Submodule.span K (Set.range (A.map (eval u)).col) := by
  let B : Matrix ρ (Option κ) (MvPolynomial τ K) :=
    Matrix.of fun i j => Option.elim j (w i) (A i)
  let F := FractionRing (MvPolynomial τ K)
  let f := algebraMap (MvPolynomial τ K) F
  have h₁ : (B.map f).rank ≤ (A.map f).rank := by
    rw [← Matrix.finrank_span_range_col,← Matrix.finrank_span_range_col]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    cases j with
    | none => exact hw
    | some j => exact Submodule.subset_span ⟨j,rfl⟩
  have h₂ : Submodule.span K (Set.range (A.map (eval u)).col) ≤
      Submodule.span K (Set.range (B.map (eval u)).col) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨some j,rfl⟩
  rw [Submodule.eq_of_le_of_finrank_le h₂ (by
    rw [Matrix.finrank_span_range_col,Matrix.finrank_span_range_col,h]
    exact le_trans (rank_map_le_of_injective B _ f (IsFractionRing.injective _ _)) h₁)]
  exact Submodule.subset_span ⟨none,rfl⟩

omit [Infinite K] [DecidableEq ι] in
lemma clear_vector (v : ρ → FieldOf ι σ K) (hv : v ≠ 0) :
    ∃ (w : ρ → Ring ι σ K) (b : FieldOf ι σ K), w ≠ 0 ∧
      (algebraMap _ (FieldOf ι σ K)) ∘ w = b • v := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Ring ι σ K)) v
  let g := algebraMap (Ring ι σ K) (FieldOf ι σ K)
  have he (i : ρ) : ∃ t, g t = g b.val * v i := by
    obtain ⟨t,h⟩ := hb i
    exact ⟨t,by simpa only [Algebra.smul_def] using h⟩
  choose w hw using he
  have hmul : g ∘ w = g b.val • v := funext hw
  refine ⟨w,g b.val,?_,hmul⟩
  intro hz
  have h₁ : g b.val ≠ 0 := fun h =>
    nonZeroDivisors.ne_zero b.property ((IsFractionRing.injective _ _) (h.trans (map_zero g).symm))
  apply smul_ne_zero h₁ hv
  rw [← hmul,hz]
  ext i
  exact map_zero g

omit [DecidableEq ι] [Fintype κ] [Fintype ρ] in
lemma test_vector (w : ρ → Ring ι σ K) (hw : w ≠ 0) :
    ∃ u : Vars ι σ → K, eval u ∘ w ≠ 0 := by
  by_contra! he
  apply hw
  funext i
  apply MvPolynomial.funext
  intro u
  have h := congrFun (he u) i
  simpa using h

omit [Infinite K] [Fintype κ] in
lemma avoid (S : Samples ι) (x : Label ι) (w : ρ → Ring ι σ K) :
    ∃ T : Samples ι, profile T = profile S ∧ x ∉ T ∧
      ∀ i j, j ∈ (w i).vars → j.1 ∉ T := by
  classical
  let B := Finset.univ.sup (fun i => (w i).vars.sup (fun j => j.1.2)) + x.2 + 1
  let f : Label ι → Label ι := fun (a,n) => (a,n+B)
  have hj : Function.Injective f := by
    rintro ⟨a,n⟩ ⟨b,m⟩
    simp [f]
  have high (y) (hy : y ∈ S.image f) : B ≤ y.2 := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hy
    exact Nat.le_add_left _ _
  refine ⟨S.image f,?_,?_,?_⟩
  · funext i
    unfold profile
    rw [Finset.filter_image, Finset.card_image_of_injective _ hj]
  · exact fun hx => by have := high _ hx; unfold B at this; omega
  · intro i j hj' ht
    have ht' := high _ ht
    have h₁ := Finset.le_sup (f:=fun j : Vars ι σ => j.1.2) hj'
    have h₂ := Finset.le_sup (f:=fun i => (w i).vars.sup (fun j => j.1.2)) (Finset.mem_univ i)
    unfold B at ht'
    omega

end Vector

/-- Each parametrized family is closed under the stated linear transformation. -/
def Preserved (e : (ρ → K) ≃ₗ[K] (ρ → K)) : Prop :=
  ∀ i u, ∃ v, chart P i v = (chart P i u).map e.toLinearMap

/-- For every nonzero vector, the inverse orbit under these transformations
spans the ambient space. -/
def Irreducible : Prop :=
  ∀ W : Submodule K (ρ → K), finrank K W < Fintype.card ρ →
    ∀ v : ρ → K, v ≠ 0 → ∃ e, Preserved P e ∧ v ∉ W.map e.toLinearMap

omit [Infinite K] [Fintype ρ] [Fintype κ] in
lemma transform (e : (ρ → K) ≃ₗ[K] (ρ → K)) (he : Preserved P e)
    (u : Label ι → σ → K) :
    ∃ y, ∀ T : Samples ι, T.sup (realized P y) = (T.sup (realized P u)).map e.toLinearMap := by
  choose f hf using he
  refine ⟨fun a => f a.1 (u a),?_⟩
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | insert x T hx ih =>
    rw [Finset.sup_insert,Finset.sup_insert,Submodule.map_sup,ih]
    exact congrArg (· ⊔ _) (hf _ _)

lemma excluding (h : Irreducible P) (S : Samples ι)
    (hs : rank (generic P) S < Fintype.card ρ) (v : ρ → K) (hv : v ≠ 0) :
    ∃ u, rank (realized P u) S = rank (generic P) S ∧ v ∉ S.sup (realized P u) := by
  obtain ⟨u,hu⟩ := rank_max P S
  obtain ⟨e,he,hw⟩ := h _ (hu.trans_lt hs) v hv
  obtain ⟨y,hy⟩ := transform P e he u
  refine ⟨y,?_,by rwa [hy]⟩
  rw [rank,hy,e.finrank_map_eq]
  exact hu

lemma escapes (h : Irreducible P) (S : Samples ι)
    (hs : rank (generic P) S < finrank (FieldOf ι σ K) (ρ → FieldOf ι σ K))
    (x : Label ι) (v : ρ → FieldOf ι σ K) (hv : v ≠ 0) :
    ∃ T : Samples ι, profile T = profile S ∧ x ∉ T ∧ v ∉ T.sup (generic P) := by
  classical
  rw [finrank_pi] at hs
  obtain ⟨w,b,hw,hw'⟩ := clear_vector v hv
  obtain ⟨T,hT,hx,ha⟩ := avoid S x w
  obtain ⟨a,ha'⟩ := test_vector w hw
  obtain ⟨u,hu,hu'⟩ := excluding P h T ((uniform P hT).trans_lt hs) _ ha'
  let y : Label ι → σ → K := fun l => if l ∈ T then u l else Function.curry a l
  have hy : T.sup (realized P y) = T.sup (realized P u) := by
    apply Finset.sup_congr rfl
    intro l hl
    simp [realized,y,hl]
  have he : eval (Function.uncurry y) ∘ w = eval a ∘ w := by
    funext i
    apply hom_congr_vars _ _ rfl
    · ext c; simp
    · intro j hj _
      simp [Function.uncurry,y,ha i j hj]
  refine ⟨T,hT,hx,?_⟩
  intro hm
  have h₁ : rank (realized P y) T = rank (generic P) T := by rw [rank,hy]; exact hu
  rw [rank_realized,rank_generic] at h₁
  apply hu'
  rw [← hy,← realize_span,← he]
  apply specialize_column _ _ _ h₁
  rw [joint_span,hw']
  exact Submodule.smul_mem _ b hm

/-- Distinct parameter variables for each label realize the hypotheses of
the heterogeneous stationary-intersection argument simultaneously. -/
theorem general (h : Irreducible P) (d : ι → ℕ)
    (hd : ∀ i, IsGreatest (Set.range fun u => ((P i).map (eval u)).rank) (d i)) :
    General (generic P) d where
  dim a := dimension P a d hd
  uniform _ _ hu := uniform P hu
  escapes := escapes P h

/-- A ground-field specialization attaining every requested column dimension. -/
theorem independent (h : Irreducible P) (d : ι → ℕ)
    (hd : ∀ i, IsGreatest (Set.range fun u => ((P i).map (eval u)).rank) (d i))
    (S : Samples ι) {D : ℕ} (hD : ∀ a ∈ S, d a.1 ≤ D)
    (hs : weight d S + (D-1)^2 ≤ Fintype.card ρ) :
    ∃ u, rank (realized P u) S = weight d S := by
  obtain ⟨u,hu⟩ := rank_max P S
  exact ⟨u,hu.trans ((general P h d hd).independent S hD (by rwa [finrank_pi]))⟩

theorem filling [Fintype ι] (h : Irreducible P) (d : ι → ℕ)
    (hd : ∀ i, IsGreatest (Set.range fun u => ((P i).map (eval u)).rank) (d i))
    (S : Samples ι) {D : ℕ} (hD : ∀ i, d i ≤ D)
    (hs : Fintype.card ρ + (D-1)*(∑ i, (d i-1)) ≤ weight d S) :
    ∃ u, rank (realized P u) S = Fintype.card ρ := by
  obtain ⟨u,hu⟩ := rank_max P S
  have hf := (general P h d hd).filling S hD (by rwa [finrank_pi])
  rw [finrank_pi] at hf
  exact ⟨u,hu.trans hf⟩

#print axioms general
#print axioms independent
#print axioms filling
end TR31.Stationary.Polynomial

module

public import MF31.Symmetry
import all MF31.Symmetry

/-!
# Commuting coordinate involutions

Each eigenvalue occurs on a joint sign space. A compatible orbit supports
one direction there. Incompatible orbits are omitted. Thus only the number
of orbits, rather than the number of coordinates, enters the order bound.
-/
@[expose] public section

namespace MF31
open Matrix
noncomputable section
open scoped Classical

variable {n : ℕ} {J : Type}
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ
local notation "Cplx" => algebraMap ℝ ℂ

namespace Symmetry

/-- Two coordinates belong to the same orbit under the generators. -/
def Linked (τ : J → Fin n → Fin n) : Fin n → Fin n → Prop :=
  Relation.EqvGen (fun i j => ∃ a, τ a i = j)

variable {τ : J → Fin n → Fin n} {i j l : Fin n}

namespace Linked

theorem step (a : J) (i : Fin n) : Linked τ (τ a i) i :=
  Relation.EqvGen.symm _ _ (.rel _ _ ⟨a,rfl⟩)

theorem refl (i : Fin n) : Linked τ i i := Relation.EqvGen.refl _
theorem symm (h : Linked τ i j) : Linked τ j i := Relation.EqvGen.symm _ _ h
theorem trans (h : Linked τ i j) (h' : Linked τ j l) : Linked τ i l :=
  Relation.EqvGen.trans _ _ _ h h'

end Linked

namespace Family

def Joint (τ : J → Fin n → Fin n) (χ : J → Bool) (x : Fin n → ℂ) : Prop :=
  ∀ a i, x (τ a i) = (sgn (χ a) ℝ : ℂ) * x i

private theorem simultaneous (A : Mat) (hτ : ∀ a, Function.Involutive (τ a))
    (hc : ∀ a b i, τ a (τ b i) = τ b (τ a i))
    (hA : ∀ a i j, A (τ a i) (τ a j) = A i j) (z : ℂ)
    (hz : z ∈ spectrum ℂ (A.map Cplx)) (T : Finset J) :
    ∃ x : Fin n → ℂ, x ≠ 0 ∧ A.map Cplx *ᵥ x = z • x ∧
      ∀ a ∈ T, x ∘ τ a = x ∨ x ∘ τ a = -x := by
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx,he⟩ := (as_vector A z).mp hz
    exact ⟨x,hx,he,by simp⟩
  | @insert a T _ ih =>
    obtain ⟨x,hx,he,hp⟩ := ih
    by_cases hg : x + x ∘ τ a = 0
    · refine ⟨x,hx,he,?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact Or.inr (eq_neg_of_add_eq_zero_right hg)
      · exact hp b hb
    refine ⟨x + x ∘ τ a, hg, ?_, ?_⟩
    · have hh (i j : Fin n) :
          A.map Cplx (τ a i) (τ a j) = A.map Cplx i j := by
        simp only [Matrix.map_apply,hA]
      rw [Matrix.mulVec_add, ← equivariant (hτ a) ℂ _ hh x, he, smul_add]
      rfl
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · left
        funext i
        simp [hτ _ i,add_comm]
      have hu : (x + x ∘ τ a) ∘ τ b = x ∘ τ b + (x ∘ τ b) ∘ τ a := by
        funext i
        simp only [Function.comp_apply, Pi.add_apply, hc a b i]
      rw [hu]
      rcases hp b hb with h|h
      · left; rw [h]
      · right; rw [h, neg_add]; rfl

theorem joint_eigenvector [Fintype J] (A : Mat) (hτ : ∀ a, Function.Involutive (τ a))
    (hc : ∀ a b i, τ a (τ b i) = τ b (τ a i))
    (hA : ∀ a i j, A (τ a i) (τ a j) = A i j) (z : ℂ)
    (hz : z ∈ spectrum ℂ (A.map Cplx)) :
    ∃ (χ : J → Bool) (x : Fin n → ℂ), x ≠ 0 ∧ A.map Cplx *ᵥ x = z • x ∧
      Joint τ χ x := by
  obtain ⟨x,hx,he,hp⟩ := simultaneous A hτ hc hA z hz Finset.univ
  refine ⟨fun a => if x ∘ τ a = x then false else true,x,hx,he,?_⟩
  intro a i
  dsimp only
  split_ifs with h
  · simpa [sgn] using congrFun h i
  · simpa [sgn] using congrFun ((hp a (Finset.mem_univ a)).resolve_left h) i

variable (χ : J → Bool)

/-- On a joint sign space the coordinates along any orbit are proportional. -/
theorem transport (h : Linked τ i j) :
    ∃ c : ℝ, c^2 = 1 ∧ ∀ x, Joint τ χ x → x i = (c:ℂ) * x j := by
  induction h with
  | rel i j h =>
    obtain ⟨a,rfl⟩ := h
    refine ⟨sgn (χ a) ℝ, by cases χ a <;> norm_num [sgn],?_⟩
    intro x hx
    rw [hx a]
    cases χ a <;> simp [sgn]
  | refl i => exact ⟨1,by simp,by simp⟩
  | symm i j _ ih =>
    obtain ⟨c,hc,he⟩ := ih
    refine ⟨c,hc,?_⟩
    intro x hx
    rw [he x hx, ← mul_assoc, ← sq, ← Complex.ofReal_pow, hc, Complex.ofReal_one, one_mul]
  | trans i j k _ _ ih ih' =>
    obtain ⟨c,hc,he⟩ := ih
    obtain ⟨d,hd,hf⟩ := ih'
    refine ⟨c*d, by rw [mul_pow,hc,hd,one_mul],?_⟩
    intro x hx
    rw [he x hx,hf x hx, Complex.ofReal_mul, mul_assoc]

def factor (τ : J → Fin n → Fin n) (χ : J → Bool) (i j : Fin n) : ℝ :=
  if h : Linked τ i j then (transport χ h).choose else 0

private theorem factor_eq (h : Linked τ i j) (x : Fin n → ℂ) (hx : Joint τ χ x) :
    (factor τ χ i j : ℂ) * x j = x i := by
  rw [factor, dite_eq_left h]
  exact ((transport χ h).choose_spec.2 x hx).symm

private theorem factor_out (h : ¬Linked τ i j) : factor τ χ i j = 0 := dite_eq_right h

def selected (τ : J → Fin n → Fin n) (χ : J → Bool) (S : Finset (Fin n)) :=
  S.filter fun i => (∃ x, Joint τ χ x ∧ x i ≠ 0) ∧ ∀ j ∈ S, Linked τ i j → i ≤ j

abbrev indices (τ : J → Fin n → Fin n) (χ : J → Bool) (S : Finset (Fin n)) :=
  Fin (selected τ χ S).card

def first (τ : J → Fin n → Fin n) (χ : J → Bool) (S : Finset (Fin n))
    (k : indices τ χ S) : Fin n := ((selected τ χ S).equivFin.symm k).val

variable {χ} {S : Finset (Fin n)}

private theorem first_mem (k : indices τ χ S) : first τ χ S k ∈ selected τ χ S :=
  ((selected τ χ S).equivFin.symm k).property

private theorem unique (k l : indices τ χ S)
    (h : Linked τ (first τ χ S k) (first τ χ S l)) : k = l := by
  have hk := Finset.mem_filter.mp (first_mem k)
  have hl := Finset.mem_filter.mp (first_mem l)
  have e := le_antisymm (hk.2.2 _ hl.1 h) (hl.2.2 _ hk.1 h.symm)
  exact (selected τ χ S).equivFin.symm.injective (Subtype.ext e)

private theorem active (k : indices τ χ S) :
    ∃ x, Joint τ χ x ∧ x (first τ χ S k) ≠ 0 :=
  (Finset.mem_filter.mp (first_mem k)).2.1

private theorem covers (hs : ∀ i, ∃ j ∈ S, Linked τ i j) (x : Fin n → ℂ)
    (hx : Joint τ χ x) (hi : x i ≠ 0) :
    ∃ k : indices τ χ S, Linked τ i (first τ χ S k) := by
  let T := S.filter (fun j => Linked τ i j)
  have ht : T.Nonempty := by
    obtain ⟨j,hj,hl⟩ := hs i
    exact ⟨j, Finset.mem_filter.mpr ⟨hj,hl⟩⟩
  let j := T.min' ht
  obtain ⟨hj,he⟩ := Finset.mem_filter.mp (show j ∈ T from Finset.min'_mem T ht)
  have hj' : j ∈ selected τ χ S := by
    refine Finset.mem_filter.mpr ⟨hj, ⟨x,hx,?_⟩, ?_⟩
    · intro hz
      exact hi ((factor_eq χ he x hx).symm.trans (by rw [hz, mul_zero]))
    · intro l hl h'
      exact T.min'_le _ (Finset.mem_filter.mpr ⟨hl,he.trans h'⟩)
  refine ⟨(selected τ χ S).equivFin ⟨j,hj'⟩,?_⟩
  simpa [first] using he

def U (τ : J → Fin n → Fin n) (χ : J → Bool) (S : Finset (Fin n)) :
    Matrix (Fin n) (indices τ χ S) ℝ := Matrix.of fun i k => factor τ χ i (first τ χ S k)

theorem disjoint : DisjointColumns (U τ χ S) := by
  intro i k l hk hl
  have h (a : indices τ χ S) (ha : U τ χ S i a ≠ 0) :
      Linked τ i (first τ χ S a) := by
    by_contra h'
    exact ha (factor_out χ h')
  exact unique k l ((h k hk).symm.trans (h l hl))

private theorem read (k l : indices τ χ S) :
    U τ χ S (first τ χ S k) l = if k = l then 1 else 0 := by
  split
  · next h =>
    subst l
    obtain ⟨x,hx,hz⟩ := active k
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ hz
    rw [Complex.ofReal_one,one_mul]
    exact factor_eq χ (Linked.refl _) x hx
  · next h => exact factor_out χ (fun he => h (unique k l he))

theorem injective : Function.Injective (U τ χ S).mulVec := by
  intro x y h
  funext k
  have he := congrFun h (first τ χ S k)
  simpa [Matrix.mulVec,dotProduct,read] using he

private theorem column (k : indices τ χ S) : Joint τ χ (fun i => (U τ χ S i k : ℂ)) := by
  obtain ⟨x,hx,hz⟩ := active k
  intro a i
  simp only [U,Matrix.of_apply]
  by_cases hi : Linked τ i (first τ χ S k)
  · apply mul_right_cancel₀ hz
    rw [factor_eq χ ((Linked.step a i).trans hi) x hx, mul_assoc, factor_eq χ hi x hx, hx a]
  · have ht : ¬Linked τ (τ a i) (first τ χ S k) :=
      fun h => hi ((Linked.step a i).symm.trans h)
    simp [factor_out χ ht, factor_out χ hi]

theorem reconstruct (hs : ∀ i, ∃ j ∈ S, Linked τ i j) (x : Fin n → ℂ)
    (hx : Joint τ χ x) : (U τ χ S).map Cplx *ᵥ (x ∘ first τ χ S) = x := by
  funext i
  change ∑ k, (factor τ χ i (first τ χ S k) : ℂ) * x (first τ χ S k) = x i
  by_cases hi : x i = 0
  · rw [hi]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hl : Linked τ i (first τ χ S k)
    · exact (factor_eq χ hl x hx).trans hi
    · simp [factor_out χ hl]
  obtain ⟨k,hk⟩ := covers hs x hx hi
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · exact factor_eq χ hk x hx
  · intro l _ h
    have hl : ¬Linked τ i (first τ χ S l) :=
      fun hl => h (unique l k (hl.symm.trans hk))
    simp [factor_out χ hl]

def block (τ : J → Fin n → Fin n) (χ : J → Bool) (S : Finset (Fin n)) (A : Mat) :=
  (A * U τ χ S).submatrix (first τ χ S) id

theorem intertwine (A : Mat) (hτ : ∀ a, Function.Involutive (τ a))
    (hA : ∀ a i j, A (τ a i) (τ a j) = A i j)
    (hs : ∀ i, ∃ j ∈ S, Linked τ i j) :
    A * U τ χ S = U τ χ S * block τ χ S A := by
  have hv (v : Fin n → ℂ) (h : Joint τ χ v) : Joint τ χ (A.map Cplx *ᵥ v) := by
    intro a i
    have he : v ∘ τ a = (sgn (χ a) ℝ : ℂ) • v := funext (h a)
    have hh (i j : Fin n) : A.map Cplx (τ a i) (τ a j) = A.map Cplx i j := by
      simp only [Matrix.map_apply,hA]
    have hf := equivariant (hτ a) ℂ _ hh v
    rw [he,Matrix.mulVec_smul] at hf
    exact congrFun hf i
  ext i j
  have hcol : Joint τ χ (fun i => ((A * U τ χ S).map Cplx) i j) := by
    rw [Matrix.map_mul]
    exact hv _ (column j)
  apply Complex.ofReal_injective
  change (A * U τ χ S).map Cplx i j = (U τ χ S * block τ χ S A).map Cplx i j
  conv_rhs => rw [Matrix.map_mul]
  exact (congrFun (reconstruct hs _ hcol) i).symm

/-- The restriction to any simultaneous sign space inherits the two-power
condition, even when some orbits vanish identically on that space. -/
theorem block_isP2 (A : Mat) (h : IsP2 A) (hτ : ∀ a, Function.Involutive (τ a))
    (hA : ∀ a i j, A (τ a i) (τ a j) = A i j)
    (hs : ∀ i, ∃ j ∈ S, Linked τ i j) : IsP2 (block τ χ S A) :=
  h.of_intertwining _ injective disjoint (intertwine A hτ hA hs)

theorem eigen [Fintype J] (A : Mat) (hτ : ∀ a, Function.Involutive (τ a))
    (hc : ∀ a b i, τ a (τ b i) = τ b (τ a i))
    (hA : ∀ a i j, A (τ a i) (τ a j) = A i j)
    (hs : ∀ i, ∃ j ∈ S, Linked τ i j)
    (z : ℂ) (hz : z ∈ spectrum ℂ (A.map Cplx)) :
    ∃ χ : J → Bool, z ∈ spectrum ℂ ((block τ χ S A).map Cplx) := by
  obtain ⟨χ,x,hx,he,hj⟩ := joint_eigenvector A hτ hc hA z hz
  refine ⟨χ,(as_vector _ z).mpr ⟨x ∘ first τ χ S,?_,?_⟩⟩
  · intro hy
    exact hx ((reconstruct hs x hj).symm.trans (by rw [hy,Matrix.mulVec_zero]))
  · have hv : (A * U τ χ S).map Cplx *ᵥ (x ∘ first τ χ S) = z • x := by
      rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, reconstruct hs x hj, he]
    exact funext fun j => congrFun hv (first τ χ S j)

end Family
end Symmetry

/-- A finite commuting family of coordinate involutions with at most six
orbits gives positive stability in arbitrary order. The set S may contain
more than one representative from one orbit. -/
theorem stability_commuting_involutions [Fintype J] (A : Mat) (h : IsP2 A)
    (τ : J → Fin n → Fin n) (hτ : ∀ a, Function.Involutive (τ a))
    (hc : ∀ a b i, τ a (τ b i) = τ b (τ a i))
    (hA : ∀ a i j, A (τ a i) (τ a j) = A i j)
    (S : Finset (Fin n)) (hs : ∀ i, ∃ j ∈ S, Symmetry.Linked τ i j)
    (hsize : S.card ≤ 6) : Stable A := by
  intro z hz
  obtain ⟨χ,hz'⟩ := Symmetry.Family.eigen A hτ hc hA hs z hz
  have hcard : (Symmetry.Family.selected τ χ S).card ≤ 6 :=
    (Finset.card_filter_le _ _).trans hsize
  exact stability_through_six _ hcard _
    (Symmetry.Family.block_isP2 (χ := χ) A h hτ hA hs) z hz'

end
end MF31

#print axioms MF31.Symmetry.Family.block_isP2
#print axioms MF31.stability_commuting_involutions

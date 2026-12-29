module

public import TR31.Split

/-!
# Mixed cubic interpolation matrices

Kind 0 is a full tangent and kind 1 varies only the last factor.
For kinds 2 and 3 the first two vectors vanish on blocks 1 and 2,
respectively. In a free carrier the third factor varies only into its
carrier block. A tagged carrier cannot use its carrier block as a tag
and can only vary its first two factors.

The predicates describe admissible columns of a witness. They allow
specialized frames, including frames with dependent vectors. In particular
the projection of a carrier to its carrier block has rank at most one. A nonzero minor
at such a frame remains a valid lower bound.
-/

@[expose] public section
namespace TR31.CubeAnchor
open Matrix
open Split (InBlock Row RowOK)

abbrev Counts := ℕ → Fin 4 → ℕ
abbrev Var := ℕ × Fin 4 × ℕ × ℕ × Fin 3
abbrev Frame (R : Type) := Var → R

structure Col where
  t : ℕ
  q : Fin 4
  j : ℕ
  i : ℕ
  l : Fin 3

variable {n h k u v : ℕ} {e : ℕ → ℕ} {a b : Counts}

/-- A tag specifies a block missed by the frame. A tagged column replaces
one vector by a coordinate in the missing block. -/
def ColOK (e : ℕ → ℕ) (h n : ℕ) (a : Counts) (c : Col) : Prop :=
  c.t ≤ h ∧ c.j < a c.t c.q ∧ c.i < n ∧ (c.t ≠ 0 → InBlock e c.t c.i) ∧
    (c.q = 1 → c.l = 2) ∧
    (2 ≤ c.q.val → c.q.val - 1 ≤ h ∧ c.t ≠ c.q.val - 1 ∧
      (c.l = 2 → c.t = 0 ∧ InBlock e (c.q.val - 1) c.i))

variable {R S : Type} [CommRing R] [CommRing S]

def entry (e : ℕ → ℕ) (x : Frame R) (r : Row 3) (c : Col) : R :=
  (Matrix.of fun i l : Fin 3 =>
    if l = c.l then (if r i = c.i then (1:R) else 0)
    else if InBlock e c.t (r i) ∨ (2 ≤ c.q.val ∧ l ≠ 2 ∧ InBlock e (c.q.val - 1) (r i)) then 0
    else x (c.t,c.q,c.j,r i,l)).det

def mat (e : ℕ → ℕ) (x : Frame R) {ι κ : Type}
    (r : ι → Row 3) (c : κ → Col) : Matrix ι κ R :=
  .of fun i j => entry e x (r i) (c j)

/-- An integral minor of order u in the mixed cubic problem. -/
def W (e : ℕ → ℕ) (h n : ℕ) (a : Counts) (u : ℕ) : Prop :=
  ∃ (r : Fin u → Row 3) (c : Fin u → Col), (∀ i, RowOK e h n (r i)) ∧
    (∀ j, ColOK e h n a (c j)) ∧ ∃ x : Frame ℤ, (mat e x r c).det ≠ 0

theorem map_minor (φ : R →+* S) (e : ℕ → ℕ) (x : Frame R)
    (r : Fin u → Row 3) (c : Fin u → Col) :
    φ (mat e x r c).det = (mat e (φ ∘ x) r c).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  change φ (entry e x (r i) (c j)) = entry e (φ ∘ x) (r i) (c j)
  unfold entry
  rw [RingHom.map_det]
  congr 1
  ext l m
  simp only [RingHom.mapMatrix_apply, map_apply, of_apply, Function.comp_apply]
  split_ifs <;> simp

/-- Any nonzero determinant modulo a nonzero natural number gives an
integral witness. No primality assumption is necessary for this direction. -/
theorem of_mod {q : ℕ} [NeZero q] (r : Fin u → Row 3) (c : Fin u → Col)
    (hr : ∀ i, RowOK e h n (r i)) (hc : ∀ j, ColOK e h n a (c j))
    (x : Frame (ZMod q)) (hx : (mat e x r c).det ≠ 0) : W e h n a u := by
  let y : Frame ℤ := fun j => (x j).val
  refine ⟨r,c,hr,hc,y,fun hy => hx ?_⟩
  have hxy : (Int.castRingHom (ZMod q)) ∘ y = x := by ext1 i; simp [y]
  have heq := map_minor (Int.castRingHom (ZMod q)) e y r c
  rwa [hxy, hy, map_zero, eq_comm] at heq

theorem W.extend (hw : W e h n a u) {n' : ℕ} {a' : Counts} (hn : n ≤ n')
    (ha : ∀ t, t ≤ h → ∀ q, a t q ≤ a' t q) : W e h n' a' u := by
  obtain ⟨r,c,hr,hc,hx⟩ := hw
  exact ⟨r,c,fun i => ⟨(hr i).1, fun j => lt_of_lt_of_le ((hr i).2.1 j) hn, (hr i).2.2⟩,
    fun j => ⟨(hc j).1, lt_of_lt_of_le (hc j).2.1 (ha _ (hc j).1 _),
      lt_of_lt_of_le (hc j).2.2.1 hn, (hc j).2.2.2⟩, hx⟩

/-- A map from witness variables to common coordinates need only admit a
left inverse for the frames used in the selected columns. -/
def Recovers {ξ : Type} (α : Var → ξ) (c : Fin u → Col) : Prop :=
  ∃ β : ξ → Var, ∀ j i l, β (α ((c j).t,(c j).q,(c j).j,i,l)) =
    ((c j).t,(c j).q,(c j).j,i,l)

lemma minor_polynomial_ne {ξ : Type} (α : Var → ξ) (e : ℕ → ℕ)
    (r : Fin u → Row 3) (c : Fin u → Col) (hα : Recovers α c)
    (x : Frame ℤ) (hx : (mat e x r c).det ≠ 0) :
    (mat e ((MvPolynomial.X : ξ → MvPolynomial ξ ℤ) ∘ α) r c).det ≠ 0 := by
  obtain ⟨β,hβ⟩ := hα
  intro hz
  apply hx
  have heq := map_minor (MvPolynomial.eval (x ∘ β)) e
    ((MvPolynomial.X : ξ → MvPolynomial ξ ℤ) ∘ α) r c
  rw [hz, map_zero] at heq
  rw [heq]
  congr 1
  ext i j
  simp [mat, entry, hβ]

/-- The two determinants can share variables even if the two original
integral witnesses assign them different values. -/
lemma simultaneous {ξ : Type} (α β : Var → ξ) (e : ℕ → ℕ)
    (r : Fin u → Row 3) (c : Fin u → Col) (s : Fin v → Row 3) (d : Fin v → Col)
    (hα : Recovers α c) (hβ : Recovers β d)
    (x y : Frame ℤ) (hx : (mat e x r c).det ≠ 0) (hy : (mat e y s d).det ≠ 0) :
    ∃ z : ξ → ℤ, (mat e (z ∘ α) r c).det ≠ 0 ∧ (mat e (z ∘ β) s d).det ≠ 0 := by
  by_contra! hbad
  apply mul_ne_zero (minor_polynomial_ne α e r c hα x hx)
    (minor_polynomial_ne β e s d hβ y hy)
  apply MvPolynomial.funext
  intro z
  rw [map_mul, map_minor, map_minor, map_zero, mul_eq_zero]
  simp only [Function.comp_def, MvPolynomial.eval_X]
  exact or_iff_not_imp_left.mpr (hbad z)

end TR31.CubeAnchor

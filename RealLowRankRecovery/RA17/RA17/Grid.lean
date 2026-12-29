import RA17.Margin

/-! Rounding the two players. A fixed rational mesh and a strict threshold
give both completeness and soundness. -/
namespace RA17
open MvPolynomial

def mesh (S D H : ℕ) := 2*S*(D*H+1)
abbrev Label (N : ℕ) := Fin (2*N+1)

def node {N : ℕ} (i : Label N) : ℚ := ((i.val : ℚ)-N)/N
noncomputable def point {α : Type} {N : ℕ} (x : α → Label N) : α → ℝ :=
  fun i => (node (x i) : ℝ)

variable {N D H S : ℕ} {α β : Type}

theorem node_cast (i : Label N) : (node i : ℝ) = ((i.val : ℝ)-N)/N := by
  simp [node]

theorem point_box (hN : 0 < N) (x : α → Label N) : Box (point x) := by
  intro i
  have hb : ((x i).val : ℝ) ≤ 2*N := by exact_mod_cast Nat.le_of_lt_succ (x i).isLt
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  unfold point
  rw [node_cast, abs_le, le_div_iff₀ hn, div_le_iff₀ hn]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (x i).val]

theorem round_node (hN : 0 < N) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ i : Label N, |x-(node i : ℝ)| ≤ (N : ℝ)⁻¹ := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  let t := x*N+N
  have ht : 0 ≤ t := by unfold t; nlinarith
  have ht' : t ≤ ((2*N : ℕ) : ℝ) := by unfold t; push_cast; nlinarith
  refine ⟨⟨⌊t⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le ht')⟩, ?_⟩
  rw [node_cast, abs_le]
  constructor
  · rw [le_sub_comm, div_le_iff₀ hn, sub_mul, neg_mul, inv_mul_cancel₀ hn.ne']
    have hh := Nat.floor_le ht
    unfold t at hh
    dsimp
    linarith
  · rw [sub_le_comm, le_div_iff₀ hn, sub_mul, inv_mul_cancel₀ hn.ne']
    have hh := Nat.lt_floor_add_one t
    unfold t at hh
    dsimp
    linarith

theorem round_box (hN : 0 < N) {x : α → ℝ} (hx : Box x) :
    ∃ y : α → Label N, ∀ i, |x i - point y i| ≤ (N:ℝ)⁻¹ := by
  choose y hy using fun i => round_node hN (hx i)
  exact ⟨y,hy⟩

theorem Budget.estimate {p : MvPolynomial α ℤ} (hp : Budget D H p)
    {x y : α → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hx : Box x) (hy : Box y)
    (hd : ∀ i, |x i - y i| ≤ δ) :
    |eval₂Hom (Int.castRingHom ℝ) y p| ≤ H ∧
    |eval₂Hom (Int.castRingHom ℝ) x p - eval₂Hom (Int.castRingHom ℝ) y p| ≤
      (D:ℝ)*H*δ := by
  let f := eval₂Hom (Int.castRingHom ℝ) x
  let g := eval₂Hom (Int.castRingHom ℝ) y
  change |g p| ≤ H ∧ |f p - g p| ≤ _
  induction hp with
  | zero => simp
  | one => simp
  | neg _ ih =>
    rw [map_neg, map_neg, abs_neg, neg_sub_neg, abs_sub_comm]
    exact ih
  | @add D H K p q _ _ ih ik =>
    rw [map_add, map_add, add_sub_add_comm, Nat.cast_add]
    constructor
    · exact (abs_add_le _ _).trans (add_le_add ih.1 ik.1)
    · exact (abs_add_le _ _).trans ((add_le_add ih.2 ik.2).trans (by apply le_of_eq; ring))
  | @varMul D H p i _ ih =>
    have h1 : f (X i) = x i := eval₂Hom_X' ..
    have h2 : g (X i) = y i := eval₂Hom_X' ..
    rw [map_mul, map_mul, h1,h2]
    constructor
    · rw [abs_mul]
      simpa using mul_le_mul (hy i) ih.1 (abs_nonneg _) zero_le_one
    · rw [show x i * f p - y i * g p = x i * (f p - g p) + (x i - y i) * g p by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,Nat.cast_add,Nat.cast_one]
      exact (add_le_add (mul_le_mul (hx i) ih.2 (abs_nonneg _) zero_le_one)
        (mul_le_mul (hd i) ih.1 (abs_nonneg _) hδ)).trans (by apply le_of_eq; ring)
  | mono _ a b ih =>
    exact ⟨ih.1.trans (Nat.cast_le.mpr b), ih.2.trans (by gcongr)⟩

theorem mesh_pos (hs : 0 < S) (D H : ℕ) : 0 < mesh S D H := by
  unfold mesh; positivity

theorem mesh_error (hs : 0 < S) (D H : ℕ) :
    (D:ℝ)*H*(mesh S D H : ℝ)⁻¹ < (S:ℝ)⁻¹ / 2 := by
  have h : (0:ℝ) < S := by exact_mod_cast hs
  unfold mesh
  push_cast
  rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  field_simp
  linarith

theorem box_elim {x : α → ℝ} {y : β → ℝ} (hx : Box x) (hy : Box y) :
    Box (Sum.elim x y) := by
  rintro (i|j)
  · exact hx i
  · exact hy j

theorem score_delta {p : MvPolynomial (α ⊕ β) ℤ} (hp : Budget D H p)
    (hs : 0 < S) {x x' : α → ℝ} {y y' : β → ℝ}
    (hx : Box x) (hx' : Box x') (hy : Box y) (hy' : Box y')
    (h1 : ∀ i, |x i - x' i| ≤ (mesh S D H : ℝ)⁻¹)
    (h2 : ∀ j, |y j - y' j| ≤ (mesh S D H : ℝ)⁻¹) :
    score p x y - score p x' y' < (S:ℝ)⁻¹/2 := by
  have he := hp.estimate (δ := (mesh S D H : ℝ)⁻¹) (by positivity)
    (box_elim hx hy) (box_elim hx' hy') (by rintro (i|j); exact h1 i; exact h2 j)
  exact (le_abs_self _).trans_lt (he.2.trans_lt (mesh_error hs D H))

def Pass (p : MvPolynomial (α ⊕ β) ℤ) (S N : ℕ) (x : α → Label N) : Prop :=
  ∀ y : β → Label N, (S:ℝ)⁻¹ / 2 < score p (point x) (point y)

theorem pass_sound {p : MvPolynomial (α ⊕ β) ℤ} (hp : Budget D H p) (hs : 0 < S)
    {x : α → Label (mesh S D H)} (hx : Pass p S _ x) :
    ∀ y : β → ℝ, Box y → 0 < score p (point x) y := by
  intro y hy
  have hn := mesh_pos hs D H
  obtain ⟨z,hz⟩ := round_box hn hy
  have h := score_delta hp hs (point_box hn x) (point_box hn x) (point_box hn z) hy
    (by intro i; simp) (fun j => by rw [abs_sub_comm]; exact hz j)
  linarith [hx z]

theorem pass_complete {p : MvPolynomial (α ⊕ β) ℤ} (hp : Budget D H p) (hs : 0 < S)
    (h : Wins p (S:ℝ)⁻¹) : ∃ x, Pass p S (mesh S D H) x := by
  obtain ⟨u,hu,hw⟩ := h
  have hn := mesh_pos hs D H
  obtain ⟨x,hx⟩ := round_box hn hu
  refine ⟨x, fun y => ?_⟩
  have hy := point_box hn y
  have he := score_delta hp hs hu (point_box hn x) hy hy hx (by intro i; simp)
  linarith [hw _ hy]

#print axioms Budget.estimate
#print axioms pass_sound
#print axioms pass_complete
end RA17

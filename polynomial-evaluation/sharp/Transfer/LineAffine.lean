module
public import Transfer.LineBasic

/-!
A quadratic-size list of sign tests suffices when every nonconstant polynomial
is affine. Sample each root and its right side, with the signs at minus infinity
covering the initial interval. No division is performed in the sign tree.
-/
@[expose] public section
namespace MF25.QE.Line
open Polynomial SignType Filter
open scoped Topology
variable {σ : Type} {n : ℕ}

/-- Boolean disjunction over an index set, evaluated until the first success. -/
def someTest : {m : ℕ} → (Fin m → Tree σ Bool) → Tree σ Bool
  | 0, _ => pure false
  | m+1, f => either (f 0) fun _ => someTest (m := m) (fun i => f i.succ)

theorem eval_someTest (v : σ → ℝ) (f : Fin n → Tree σ Bool) :
    Tree.eval v (someTest f) = true ↔ ∃ i, Tree.eval v (f i) = true := by
  induction n with
  | zero => simp [someTest]
  | succ m ih => rw [someTest,eval_either,ih,Fin.exists_fin_succ]

noncomputable def crossing (p : ℝ[X]) : ℝ := -p.coeff 0 / p.coeff 1

theorem slope_ne {p : ℝ[X]} (h : p.natDegree = 1) : p.coeff 1 ≠ 0 := by
  rw [← h,coeff_natDegree,leadingCoeff_ne_zero]
  intro hz
  simp [hz] at h

theorem linear_eval {p : ℝ[X]} (h : p.natDegree = 1) (x : ℝ) :
    p.eval x = p.coeff 1 * x + p.coeff 0 := by
  conv => lhs; rw [eq_X_add_C_of_natDegree_le_one h.le]
  simp

theorem linear_sign {p : ℝ[X]} (h : p.natDegree = 1) (x : ℝ) :
    sign (p.eval x) = sign p.leadingCoeff * sign (x - crossing p) := by
  have hn := slope_ne h
  have he : p.eval x = p.coeff 1 * (x - crossing p) := by
    rw [linear_eval h,crossing]
    field_simp
    ring
  rw [he,sign_mul,leadingCoeff,h]

/-- A zero entry at an affine root becomes the slope sign immediately to its right. -/
def nextSign (s a : SignType) : SignType := if s = 0 then a else s

private theorem nextSign_eq {p : ℝ[X]} (h : p.natDegree = 1)
    {x y : ℝ} (hxy : x < y) (hgap : crossing p ≤ x ∨ y < crossing p) :
    nextSign (sign (p.eval x)) (sign p.leadingCoeff) = sign (p.eval y) := by
  rw [linear_sign h,linear_sign h]
  unfold nextSign
  rcases hgap with h₁|h₂
  · rw [sign_pos (sub_pos.mpr (h₁.trans_lt hxy)),mul_one]
    rcases h₁.eq_or_lt with rfl|hlt
    · simp
    · simp [sign_pos (sub_pos.mpr hlt)]
  · have hz : sign p.leadingCoeff ≠ 0 := by rw [sign_ne_zero,leadingCoeff,h]; exact slope_ne h
    rw [sign_neg (sub_neg.mpr (hxy.trans h₂)),sign_neg (sub_neg.mpr h₂)]
    simp [hz]

private theorem rightSigns (Q : Fin n → ℝ[X]) (h : ∀ i, (Q i).natDegree = 1) (x : ℝ) :
    ∃ y, (fun i => nextSign (sign ((Q i).eval x)) (sign (Q i).leadingCoeff)) =
      (fun i => sign ((Q i).eval y)) := by
  have a : ∀ᶠ y in 𝓝[>] x, x < y := self_mem_nhdsWithin
  have b : ∀ᶠ y in 𝓝[>] x, ∀ i, crossing (Q i) ≤ x ∨ y < crossing (Q i) := by
    rw [eventually_all]
    intro i
    rcases le_or_gt (crossing (Q i)) x with le|gt
    · exact Eventually.of_forall fun _ => Or.inl le
    · exact ((eventually_lt_nhds gt).filter_mono nhdsWithin_le_nhds).mono fun _ lt => Or.inr lt
  obtain ⟨y,hy,hy'⟩ := (a.and b).exists
  exact ⟨y, funext fun i => nextSign_eq (h i) hy (hy' i)⟩

theorem affineSamples (Q : Fin n → ℝ[X]) (h : ∀ i, (Q i).natDegree = 1)
    (g : (Fin n → SignType) → Bool) :
    (g (fun i => left (heads Q i)) = true ∨ ∃ i,
      g (fun j => sign ((Q j).eval (crossing (Q i)))) = true ∨
      g (fun j => nextSign (sign ((Q j).eval (crossing (Q i)))) (sign (Q j).leadingCoeff)) = true) ↔
    ∃ x, g (fun j => sign ((Q j).eval x)) = true := by
  constructor
  · rintro (hl|⟨i,ha|hb⟩)
    · have hev : ∀ᶠ x : ℝ in atBot, ∀ i, x < crossing (Q i) :=
        eventually_all.mpr fun i => eventually_lt_atBot _
      obtain ⟨x,hx⟩ := hev.exists
      refine ⟨x,?_⟩
      simpa only [linear_sign (h _),sign_neg (sub_neg.mpr (hx _)),left,heads,h,pow_one] using hl
    · exact ⟨_,ha⟩
    · obtain ⟨y,hy⟩ := rightSigns Q h (crossing (Q i))
      exact ⟨y,hy ▸ hb⟩
  · rintro ⟨x,hx⟩
    let S := Finset.univ.filter (fun i => crossing (Q i) ≤ x)
    by_cases hs : S.Nonempty
    · obtain ⟨i,hi,hmax⟩ := S.exists_max_image (fun j => crossing (Q j)) hs
      refine Or.inr ⟨i,?_⟩
      rcases (Finset.mem_filter.mp hi).2.eq_or_lt with rfl|hlt
      · exact Or.inl hx
      have he (j : Fin n) : nextSign (sign ((Q j).eval (crossing (Q i))))
          (sign (Q j).leadingCoeff) = sign ((Q j).eval x) := by
        apply nextSign_eq (h j) hlt
        exact or_iff_not_imp_right.mpr fun hh =>
          hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_of_not_gt hh⟩)
      exact Or.inr (by simp only [he]; exact hx)
    · have lt (i : Fin n) : x < crossing (Q i) := lt_of_not_ge fun hi =>
        hs ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
      left
      simpa only [linear_sign (h _),sign_neg (sub_neg.mpr (lt _)),left,heads,h,pow_one] using hx

def pair (p q : U σ) (a : SignType) : Tree σ SignType :=
  .branch (p.coeff 1 * q.coeff 0 - q.coeff 1 * p.coeff 0) fun s => .leaf (a * s)

theorem eval_pair (v : σ → ℝ) (p q : U σ) (hp : (U.eval v p).natDegree = 1)
    (hq : (U.eval v q).natDegree = 1) :
    Tree.eval v (pair p q (sign (U.eval v p).leadingCoeff)) =
      sign ((U.eval v q).eval (crossing (U.eval v p))) := by
  simp only [pair,Tree.eval,E.eval_sub,E.eval_mul,U.eval_coeff,← sign_mul,leadingCoeff,hp]
  have hn := slope_ne hp
  have he : (U.eval v p).coeff 1 *
      ((U.eval v p).coeff 1 * (U.eval v q).coeff 0 - (U.eval v q).coeff 1 * (U.eval v p).coeff 0)
      = (U.eval v p).coeff 1 ^ 2 * ((U.eval v q).eval (crossing (U.eval v p))) := by
    rw [linear_eval hq,crossing]
    field_simp
    ring
  rw [he,sign_mul,sign_pos (sq_pos_of_ne_zero hn),one_mul]

def affine (Q : Fin n → U σ) (h : Fin n → ℕ × SignType)
    (g : (Fin n → SignType) → Bool) : Tree σ Bool :=
  either (pure (g fun i => left (h i))) fun _ =>
    someTest fun i => do
      let s ← table (fun j => if i = j then pure 0 else pair (Q i) (Q j) (h i).2)
      pure (g s || g (fun j => nextSign (s j) (h j).2))

theorem eval_affine (v : σ → ℝ) (Q : Fin n → U σ) (h : ∀ i, (U.eval v (Q i)).natDegree = 1)
    (g : (Fin n → SignType) → Bool) :
    Tree.eval v (affine Q (heads fun i => U.eval v (Q i)) g) = true ↔
      ∃ x : ℝ, g (fun i => sign ((U.eval v (Q i)).eval x)) = true := by
  have hh (i j : Fin n) :
      Tree.eval v (if i = j then pure 0 else pair (Q i) (Q j) (sign (U.eval v (Q i)).leadingCoeff))
        = sign ((U.eval v (Q j)).eval (crossing (U.eval v (Q i)))) := by
    split
    · subst j
      simp [linear_sign (h i)]
    · exact eval_pair v (Q i) (Q j) (h i) (h j)
  simp only [affine,eval_either,Tree.eval_pure,eval_someTest,Tree.eval_mbind,eval_table,
    heads,hh,Bool.or_eq_true]
  exact affineSamples (fun i => U.eval v (Q i)) h g

end MF25.QE.Line

import KE01.Uniform

/-! Constructive concatenation of sparse layer factors, with a dependent
inner dimension. All column labels come directly from ordered finite sets. -/
noncomputable section
open Matrix Finset
namespace KE01.Cubic

structure Factors (n : ℕ) where
  r : ℕ
  F : Matrix (Fin n) (Fin r) ℝ
  G : Matrix (Fin r) (Fin n) ℝ

variable {n l d k : ℕ}

def Factors.join (u v : Factors n) : Factors n :=
  ⟨u.r+v.r, joinCols u.F v.F, joinRows u.G v.G⟩

def concat : {l : ℕ} → (Fin l → Factors n) → Factors n
  | 0, _ => ⟨0,0,0⟩
  | _+1, f => (f 0).join (concat fun i => f i.succ)

theorem concat_spec (f : Fin l → Factors n)
    (hf : ∀ i a, rowWidth (f i).F a ≤ d) (hg : ∀ i a, rowWidth (f i).Gᵀ a ≤ d) :
    let u := concat f
    u.r = ∑ i, (f i).r ∧ (∑ i, (f i).F * (f i).G) = u.F * u.G ∧
    (∀ a, rowWidth u.F a ≤ l*d) ∧ (∀ a, rowWidth u.Gᵀ a ≤ l*d) := by
  induction l with
  | zero => simp [concat, rowWidth]; exact (Matrix.zero_mul _).symm
  | succ l ih =>
    obtain ⟨hr, he, hw, hz⟩ := ih (fun i => f i.succ) (fun i => hf _) (fun i => hg _)
    dsimp only [concat, Factors.join]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, add_mul, one_mul, add_comm _ d]
    refine ⟨congrArg ((f 0).r + ·) hr, sum_factor rfl he, ?_, ?_⟩
    · intro i
      rw [join_width]
      exact Nat.add_le_add (hf 0 i) (hw i)
    · intro i
      rw [join_width_t]
      exact Nat.add_le_add (hg 0 i) (hz i)

def layer (B : Mat n) (s : Finset (Fin n)) (flip : Bool) : Factors n :=
  ⟨s.card, if flip then (packed B s)ᵀ else selector s,
    if flip then (selector s)ᵀ else packed B s⟩

def collected (p : Plan n l) (A : Mat n) (d k : ℕ) :=
  concat fun i => layer (p.block A i) (p.chosen A d k i) (p.flip i)

theorem collected_spec (p : Plan n l) (A : Mat n) (d k : ℕ)
    (hd : 1 ≤ d) (h : p.Valid A d) :
    let u := collected p A d k
    u.r = p.width A d k ∧ p.approx A d k = u.F * u.G ∧
    (∀ a, rowWidth u.F a ≤ l*d) ∧ (∀ a, rowWidth u.Gᵀ a ≤ l*d) := by
  let f := fun i => layer (p.block A i) (p.chosen A d k i) (p.flip i)
  have hw (i : Fin l) (a : Fin n) :
      rowWidth (f i).F a ≤ d ∧ rowWidth (f i).Gᵀ a ≤ d := by
    have hs := (selector_width (p.chosen A d k i) a).trans hd
    have hp := (packed_width (p.block A i) (p.chosen A d k i) a).trans (h.2 i a)
    cases e : p.flip i <;> simp [f, layer, e, hp, hs]
  obtain ⟨hr,he,hf,hg⟩ := concat_spec f (fun i a => (hw i a).1) (fun i a => (hw i a).2)
  refine ⟨hr, Eq.trans ?_ he, hf, hg⟩
  apply sum_congr rfl
  intro i _
  cases e : p.flip i <;> simp [f, layer, orient, e, rows_factor] <;> rfl

end KE01.Cubic

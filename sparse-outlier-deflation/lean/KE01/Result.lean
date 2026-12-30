import KE01.Kernel

noncomputable section
open Matrix Finset
namespace KE01
variable {n l : ℕ}

def sufficient (l d : ℕ) (κ ε : ℝ) (t : ℕ) : Prop :=
  (Real.sqrt (2 * quality l d κ) + 1) / 4 *
    Real.log (8 * quality l d κ / ε ^ 2) ≤ (t : ℝ)

/-- The main deterministic result. A plan lists the rectangles of a peeling.
The sparse branch applies when its total selected width is strictly smaller than n.
Gram contribution counts and the field charge of the entire iterative stage are
included. The dense core construction cost is analyzed separately in the paper. -/
theorem deflated_solve {A : Mat n} {d k : ℕ} {κ ε : ℝ} (p : Plan n l)
    (hA : IsUnit A.det) (h : p.Valid A d) (hr : p.width A d k < n)
    (htail : sv A k ≤ κ * sv A (n-1)) (hε : 0 < ε) :
    let r := p.width A d k
    let β := p.shift A d k
    let w := l * max 1 d
    r ≤ l * (2*d*k) ∧ 0 < β ∧
    ∃ (F : Matrix (Fin n) (Fin r) ℝ) (G : Matrix (Fin r) (Fin n) ℝ),
      p.approx A d k = F * G ∧ IsUnit (β • (1 : Mat r) + (Fᵀ * F) * (G * Gᵀ)) ∧
      gramTerms F ≤ n*w^2 ∧ gramTerms Gᵀ ≤ n*w^2 ∧ nnz G ≤ n*w ∧
      ∀ (b : Vec n) (t : ℕ), sufficient l d κ ε t →
        let out := solve A G (coreMap β F G) β⁻¹ b t
        len2 (A *ᵥ out.val - b) ≤ ε^2 * len2 b ∧
        out.ops ≤ workBound n (nnz A) (n*w) (l*(2*d*k)) t := by
  let β := p.shift A d k
  have hp : 0 < β := p.pos_shift A d k hA h hr
  obtain ⟨F,G,hFG,hF,hG⟩ := p.packing A d k h
  have hw := p.width_bound A d k
  have hn := nnz_bound hG
  rw [nnz_trans] at hn
  refine ⟨hw, hp, F, G, hFG, core_isUnit _ _ hp, gramTerms_le hF, gramTerms_le hG,
    hn, fun b t ht => ?_⟩
  constructor
  · rw [solve_spec hFG hp]
    have hq : 2 ≤ quality l d κ := by unfold quality; simp; positivity
    exact dual_bound_eps hA (shifted_gram_pos _ hp) (C := quality l d κ)
      (by linarith) (fun x => (p.sandwich A d k h htail x).1)
      (fun x => (p.sandwich A d k h htail x).2)
      b t (by linarith) hε ht
  · rw [solve_ops]
    unfold workBound
    gcongr

/-- A column degree bound alone gives a one-layer plan. -/
def single (n : ℕ) : Plan n 1 := ⟨fun _ => univ, fun _ => univ, fun _ => false⟩

theorem single_valid {A : Mat n} {d : ℕ} (hd : Thin A d) : (single n).Valid A d := by
  have he (M : Mat n) : restrictRows M univ = M := by ext; simp [restrictRows]
  simpa [Plan.Valid, single, Plan.block, orient, he] using hd

theorem dense_branch {A : Mat n} (hA : IsUnit A.det) (b : Vec n) :
    len2 (A *ᵥ (A⁻¹ *ᵥ b) - b) = 0 := by
  rw [mulVec_mulVec, mul_nonsing_inv A hA, one_mulVec, sub_self]
  simp [len2]

end KE01

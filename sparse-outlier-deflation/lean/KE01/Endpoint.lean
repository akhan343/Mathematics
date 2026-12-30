import KE01.Tail
import KE01.StackLeverage

noncomputable section
open Matrix Finset
namespace KE01

variable {n : ℕ}

/-- The terminal matrix switches to the entire input in the small-dimension regime. -/
def endpoint (A : Mat n) (d k : ℕ) := if n ≤ k*d then A else terminal A d k

theorem endpoint_structure {A : Mat n} {k d : ℕ} (hd : 0 < d)
    (hsize : n ≤ k*d ∨ nnz A ≤ k*d^2) :
    SqBound (A - endpoint A d k) (2*d*sv A k ^ 2) ∧
    ∃ L E : Mat n, endpoint A d k = L + E ∧ L.rank ≤ 2*k ∧
      SqBound E (4 * sv A k ^ 2) ∧ energy E ≤ 3*k*d*sv A k ^ 2 := by
  unfold endpoint
  split
  next h =>
    obtain ⟨L,E,he,hr,hb⟩ := truncate_svd A k
    refine ⟨?_, L, E, he, by omega, ?_, ?_⟩
    · intro x
      rw [sub_self, zero_mulVec, len2, zero_dotProduct]
      exact mul_nonneg (by positivity) (len2_nonneg _)
    · intro x
      exact (hb x).trans (mul_le_mul_of_nonneg_right
        (by linarith [sq_nonneg (sv A k)]) (len2_nonneg _))
    · have ht := sum_le_sum (s := univ) (fun i _ => hb.row i)
      rw [sum_const, card_fin, nsmul_eq_mul] at ht
      have hn : (n:ℝ) ≤ k*(d:ℝ) := by exact_mod_cast h
      exact ht.trans (mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg (α := ℝ) n)])
        (sq_nonneg _))
  next h => exact compression hd (hsize.resolve_left h)

/-- Terminal compression simultaneously gives ridge equivalence and a
dimension bound. There is no supplied low-rank approximation or eigenbasis. -/
theorem endpoint_bound {A : Mat n} {k d : ℕ} {v : ℝ}
    (hd : 0 < d) (hsize : n ≤ k*d ∨ nnz A ≤ k*d^2)
    (hv : 0 < v) (hu : d * sv A k ^ 2 ≤ v) :
    let M := endpoint A d k
    (∀ x, Stack.ridge A v x ≤ 5 * Stack.ridge M v x ∧
      Stack.ridge M v x ≤ 5 * Stack.ridge A v x) ∧
    (∑ i, Stack.score M v i) ≤ 5*k := by
  obtain ⟨he,L,E,hA,hr,_,hb⟩ := endpoint_structure hd hsize
  dsimp only
  constructor
  · refine Stack.mask_compare ?_
    intro x
    exact (he x).trans (mul_le_mul_of_nonneg_right (by linarith) (len2_nonneg _))
  · refine (Stack.score_mass hv hA).trans ?_
    have h₁ : Stack.frob2 E / v ≤ 3*k := by
      apply (div_le_iff₀ hv).mpr
      exact hb.trans (by rw [mul_assoc (3*(k:ℝ))]; gcongr)
    have h₂ : (L.rank:ℝ) ≤ 2*k := by exact_mod_cast hr
    linarith

theorem last_transition {A : Mat n} {k d m r t : ℕ} {u v : ℝ}
    {B : Stack.Rect m n} {F : Stack.Rect r n} {S : Stack.Rect t n}
    (hd : 0 < d) (hsize : n ≤ k*d ∨ nnz A ≤ k*d^2)
    (hu : 0 < u) (hfloor : d * sv A k ^ 2 ≤ u) (hvu : v ≤ u)
    (hc : Stack.Joint B F S v) (hB : Stack.Approx A B v)
    (hF : Stack.Approx (endpoint A d k) F u) (x : Vec t) :
    Stack.ridge (B * Sᵀ) u x ≤ 91 * Stack.ridge (F * Sᵀ) u x ∧
    Stack.ridge (F * Sᵀ) u x ≤ 91 * Stack.ridge (B * Sᵀ) u x := by
  apply Stack.primal91 hu hvu _ hc hB hF
  intro y
  exact ((endpoint_structure hd hsize).1 y).trans
    (mul_le_mul_of_nonneg_right (by linarith) (len2_nonneg _))

end KE01

import KE01.Conditional

/-! # Spectral success and entry counts in the same paired-column experiment -/

noncomputable section
open Matrix Finset
namespace KE01.TracePower
open KE01.Stack
variable {Ω : Type} [Fintype Ω] {n d k L t : ℕ} {f θ u g a : ℝ}

structure Saved (Ω : Type) (n : ℕ) where
  r : Ω → Rates n
  z : Ω → Bits n

namespace Saved
variable (B : Saved Ω n)

def mul (h : Ω) : Vec n := fun i => Real.sqrt ((B.r h).wt (B.z h) i)

def tall (A : Mat n) (h : Ω) := (B.r h).sample A (B.z h)

def short (A : Mat n) (h : Ω) := (B.r h).S (B.z h) * A

omit [Fintype Ω] in
theorem zero_mul (h : Ω) (i : Fin n) (hi : B.z h i = false) : B.mul h i = 0 := by
  simp [mul, Rates.wt, hi]

def lift (Λ : Type) : Saved (Ω × Λ) n :=
  ⟨fun h => B.r h.1, fun h => B.z h.1⟩

/-- The induction invariant for a retained row sample. -/
structure Valid (p : History Ω) (A : Mat n) (u g f : ℝ) (L : ℕ) : Prop where
  approx : ∀ h, 0 < p.mass h → Approx A (B.short A h) u
  weight : ∀ i, p.avg (fun h => (B.mul h i)^2) ≤ 1
  rate : ∀ i, p.avg (fun h => bit (B.z h i)) ≤ multiplier L g * score A (g*u) i + 4*f

variable {B} {A : Mat n} {p : History Ω}

theorem Valid.lift {Λ : Type} [Fintype Λ] (h : B.Valid p A u g f L) (q : Ω → History Λ) :
    (B.lift Λ).Valid (branch p q) A u g f L where
  approx w hw := h.approx w.1 (branch_pos hw).1
  weight i := (branch_old p q (fun a => (B.mul a i)^2) (fun _ => sq_nonneg _)).trans
    (h.weight i)
  rate i := (branch_old p q (fun a => bit (B.z a i)) (fun _ => bit_nn _)).trans (h.rate i)

theorem Valid.shrink {q : History Ω} (h : B.Valid p A u g f L) (hq : Dominated q p) :
    B.Valid q A u g f L where
  approx w hw := h.approx w (hw.trans_le (hq w))
  weight i := (hq.avg (fun a => (B.mul a i)^2) (fun _ => sq_nonneg _)).trans (h.weight i)
  rate i := (hq.avg (fun a => bit (B.z a i)) (fun _ => bit_nn _)).trans (h.rate i)

end Saved

abbrev EdgeProbes (L n : ℕ) := Probes L (n+(n+n))
abbrev EdgeOutcome (L n : ℕ) := EdgeProbes L n × Bits n

def edgeRates (B F : Saved Ω n) (A Y : Mat n) (Q : Ω → Mat (n+n)) (a g f : ℝ)
    (L t : ℕ) (h : Ω) :=
  probeRates (join (B.tall A h) (F.tall Y h))ᵀ (Q h) a g f L t

/-- Rows are any saved histories with the stated second-moment bounds.
For each history, the probes use a symmetric Q at the larger shift.
The expected entry bound applies separately to either component. -/
theorem paired_step {A Y : Mat n} (hd : 0 < d) (hN : n ≤ k*d ∨ nnz A ≤ k*d^2)
    (hY : Y = A ∨ Y = endpoint A d k)
    (p : History Ω) (B F : Saved Ω n)
    (hw : ∀ i, p.avg (fun h => (B.mul h i)^2) ≤ 1)
    (hz : ∀ i, p.avg (fun h => (F.mul h i)^2) ≤ 1)
    (Q : Ω → Mat (n+n)) (hu : 0 < u) (hg : 1 ≤ g) (ha : a^2 = g*u)
    (ht : 0 < θ)
    (hQ : ∀ h, 0 < p.mass h →
      Accuracy (join (B.tall A h) (F.tall Y h))ᵀ (Q h) (g*u) θ)
    (hs : θ^2 * (n+(n+n) : ℕ) ≤ 1/400) (hL : 10 ≤ L) (hn : n+n ≤ 2^L)
    (hf : (1/4)^t ≤ f) (hf' : f ≤ 1) :
    let r := edgeRates B F A Y Q a g f L t
    let c := multiplier L g
    ∃ q : Ω → History (EdgeOutcome L n),
      let S := fun h (w : EdgeOutcome L n) => (r h w.1).S w.2
      (∀ h, Dominated (q h) (experiment (r h))) ∧
      (∀ h, 0 < p.mass h → 1 - 2*allowance L ≤ totalMass (q h)) ∧
      (∀ h w, 0 < (q h).mass w → Joint (B.short A h) (F.short Y h) (S h w) u) ∧
      p.avg (fun h => (q h).avg fun w => (selected w.2 : ℝ)) ≤
        3*c*k + n*(c*(8*sv A k^2/(g*u))+4*f) ∧
      ∀ (R : Mat n) (U : Saved Ω n) (v b j : ℝ),
        (R = A ∨ R = Y) → 0 < v → 0 ≤ b → 0 ≤ j →
        (∀ i, p.avg (fun h => bit (U.z h i)) ≤ b * score R v i + j) →
        p.avg (fun h => (q h).avg fun w => (nnz (U.short R h * (S h w)ᵀ) : ℝ)) ≤
          9*b*c*(k:ℝ)^2 +
          ((b*(4*sv A k^2/v)+j)*c + (c*(8*sv A k^2/(g*u))+4*f))*nnz A := by
  intro r c
  obtain ⟨q,hdom,hb,hjoint,hbit,_⟩ := conditional_live p
    (fun h => (join (B.tall A h) (F.tall Y h))ᵀ) Q hu hg ha ht hQ hs hL (by omega) hn hf hf'
  let S := fun h (w : EdgeOutcome L n) => (r h w.1).S w.2
  have hg' : 0 < g := by linarith
  have hc : 0 ≤ c := multiplier_nn L hg
  have hf0 : 0 < f := lt_of_lt_of_le (by positivity) hf
  have hcol (h : Ω) (i : Fin n) : (q h).avg (fun w => bit (w.2 i)) ≤
      c * score (paired A Y (B.mul h) (F.mul h))ᵀ (g*u) i + 4*f := hbit h i
  refine ⟨q,hdom,hb,?_,?_,?_⟩
  · intro h w hh
    exact joint_unpad (B.z h) (F.z h) ((B.r h).pad_sample (B.z h) A)
      ((F.r h).pad_sample (F.z h) Y) (joint_of_sample _ _ (hjoint h w hh))
  · exact interior_columns hd hN hY p q (fun _ w => w.2) hw hz (by positivity)
      hc (by positivity) hcol
  · intro R U v b j hR hv hb' hj' hr
    let cm := fun h (w : EdgeOutcome L n) (i : Fin n) =>
      Real.sqrt ((r h w.1).wt w.2 i)
    have hcm (h) (w : EdgeOutcome L n) (i : Fin n) (hi : w.2 i = false) : cm h w i = 0 := by
      simp [cm,Rates.wt,hi]
    have he := expected_entries hd hN hY hR p q U.z (fun _ w => w.2) hw hz
      (show 0 < g*u by positivity) hv hb' hj' hc (by positivity) hr hcol
      U.mul cm U.zero_mul hcm
    refine le_trans (le_of_eq ?_) he
    congr 1
    funext h
    congr 1
    funext w
    exact congrArg Nat.cast ((U.r h).compact_nnz (r h w.1) R (U.z h) w.2)

end KE01.TracePower

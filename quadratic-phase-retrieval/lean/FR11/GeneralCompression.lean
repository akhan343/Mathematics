module

public import FR11.GeneralGain

/-!
# Lifting a family of discarded rows to larger signal dimensions

Orthonormal rows that are inexpensive to discard remain inexpensive to
discard after zero-padding the matrices. This also produces dimension
recursions for arbitrary orthonormal measurement families.
-/

@[expose] public section
noncomputable section

open Matrix Complex
open scoped ComplexConjugate

namespace FR11.Stability

open Pauli

variable {d n m q : ℕ}

def Discard (B : Family ℂ d n) (loss : ℝ) : Prop :=
  ∀ H ∈ differenceCone ℂ d, energy B H ≤ loss * frob H

theorem Discard.complement {B : Family ℂ d n} {loss : ℝ}
    (h : Discard B loss) (ho : Ortho B) :
    ∃ A : Family ℂ d (d*d-n), Ortho A ∧ Stable A (1-loss) := by
  obtain ⟨A,ha,he⟩ := ho.complement
  refine ⟨A,ha,fun H hH => ?_⟩
  linarith [he H (differenceCone_hermitian hH),h H hH]

/-- Embed the first q coordinate vectors into d dimensions. -/
def embedding (h : q ≤ d) : Matrix (Fin d) (Fin q) ℂ :=
  Matrix.of fun i j => if i = j.castLE h then 1 else 0

theorem embedding_isometry (h : q ≤ d) : (embedding h)ᴴ * embedding h = 1 := by
  ext i j
  simp [Matrix.mul_apply,embedding,eq_comm,Matrix.one_apply]

def expand (h : q ≤ d) (B : Mat q) : Mat d := embedding h * B * (embedding h)ᴴ

def compress (h : q ≤ d) (H : Mat d) : Mat q := (embedding h)ᴴ * H * embedding h

theorem compress_expand (h : q ≤ d) (B : Mat q) : compress h (expand h B) = B := by
  rw [compress,expand,← Matrix.mul_assoc,← Matrix.mul_assoc,embedding_isometry,Matrix.one_mul,Matrix.mul_assoc,
    embedding_isometry,Matrix.mul_one]

theorem expand_hermitian (h : q ≤ d) {B : Mat q} (hb : B.IsHermitian) :
    (expand h B).IsHermitian := by
  rw [IsHermitian,expand,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    hb.eq,Matrix.mul_assoc]

theorem compress_hermitian (h : q ≤ d) {H : Mat d} (hh : H.IsHermitian) :
    (compress h H).IsHermitian := by
  rw [IsHermitian,compress,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    hh.eq,Matrix.mul_assoc]

theorem trace_expand (h : q ≤ d) (B : Mat q) (H : Mat d) :
    trace (expand h B * H) = trace (B * compress h H) := by
  rw [expand,compress,Matrix.mul_assoc,Matrix.mul_assoc,trace_mul_comm (embedding h),
    Matrix.mul_assoc,Matrix.mul_assoc]

theorem compress_cone (h : q ≤ d) {H : Mat d} (he : H ∈ differenceCone ℂ d) :
    compress h H ∈ differenceCone ℂ q := by
  obtain ⟨x,y,rfl⟩ := he
  refine ⟨(embedding h)ᴴ *ᵥ x,(embedding h)ᴴ *ᵥ y,?_⟩
  simp only [compress,lift,Matrix.mul_sub,Matrix.sub_mul,mul_vecMulVec,vecMulVec_mul,star_mulVec,
    conjTranspose_conjTranspose]

theorem compress_frob (h : q ≤ d) {H : Mat d} (hh : H.IsHermitian) :
    frob (compress h H) ≤ frob H := by
  let B := compress h H
  have hb : B.IsHermitian := compress_hermitian h hh
  have ha := expand_hermitian h hb
  have he : 0 ≤ frob (expand h B - (1 : ℝ) • H) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => normSq_nonneg _
  rw [frob_sub ha hh, frob_trace ha,trace_expand,compress_expand, trace_expand,
    ← frob_trace hb] at he
  change frob B ≤ _
  linarith

theorem Ortho.expand {B : Family ℂ q n} (ho : Ortho B) (h : q ≤ d) :
    Ortho (fun i => Stability.expand h (B i)) := by
  refine ⟨fun i => expand_hermitian h (ho.herm i),fun i j => ?_⟩
  rw [trace_expand,compress_expand,ho.gram]

theorem Discard.expand {B : Family ℂ q n} {loss : ℝ}
    (hb : Discard B loss) (h : q ≤ d) (hl : 0 ≤ loss) :
    Discard (fun i => Stability.expand h (B i)) loss := by
  intro H he
  have ht : energy (fun i => Stability.expand h (B i)) H = energy B (compress h H) := by
    simp only [energy,trace_expand]
  rw [ht]
  exact (hb _ (compress_cone h he)).trans
    (mul_le_mul_of_nonneg_left (compress_frob h (differenceCone_hermitian he)) hl)

end FR11.Stability

module
public import RA18.SplitPivot
@[expose] public section
/-! Every separating selection at equality has a nonnegative difference
with a one-dimensional kernel. -/
open Matrix Finset
open scoped Classical
noncomputable section
namespace RA18.Cuts
open Contact Complete
variable {r : ℕ}
local notation "V" => (Fin r → ℝ)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Frame ι r} {S : Finset ι} {w : ι → ℝ}
variable {B C : Frame (↥S) r} {b : ↥S → ℝ}
variable {U : Finset (↥S)} {Y : Finset ι}

omit [Fintype ι] [DecidableEq ι] in
lemma Base.line (D : Base A S B C b) (i : ↥S) (a : ι) :
    C i ⬝ᵥ A a ≠ 0 := by
  obtain ⟨j,hj⟩ := D.simple.nonconstant (D.ins a) i
  have he := D.factor a hj
  exact left_ne_zero_of_mul (he.2.symm.trans_lt he.1).ne

omit [Fintype ι] [DecidableEq ι] in
lemma Base.far (D : Base A S B C b) (i : ↥S) (a p : ι)
    (hc : ∀ j, coord B (A a) j = coord B (A a) i →
      coord B (A p) j = coord B (A p) i) :
    C i ⬝ᵥ A p = (C i ⬝ᵥ A a)*(A p ⬝ᵥ A a) := by
  have hz : ∑ j, coord B (A p) j * off B (A a) i j =
      ∑ j, coord B (A p) i * off B (A a) i j := by
    apply sum_congr rfl
    intro j _
    by_cases hj : coord B (A a) j = coord B (A a) i
    · rw [hc j hj]
    simp [off,D.simple.cross (D.ins a) i j (Ne.symm hj)]
  rw [← mul_sum,D.simple.off_sum,mul_zero,D.simple.weighted,D.simple.restore,
    dotProduct_comm (A p) (B i),D.repr,smul_dotProduct,smul_dotProduct,
    smul_eq_mul,smul_eq_mul] at hz
  apply mul_left_cancel₀ (D.pos i).ne'
  linarith only [hz]

def slack (A : Frame ι r) (C : Frame (↥S) r)
    (U : Finset (↥S)) (Y : Finset ι) (x : V) :=
  x ⬝ᵥ x + sample A Y x - sample C U x

omit [Fintype ι] in
theorem Base.sharp (D : Base A S B C b) (H : Compatible A B)
    (h : Separates A B U Y) (hs : U.card = Y.card+1) :
    Sharp (slack A C U Y) := by
  induction Y using Finset.strongInductionOn generalizing U with
  | _ Y ih =>
    by_cases hy : Y.Nonempty
    · obtain ⟨a,ha,i,hi,h0,h1,h2⟩ := D.peel H h hs hy
      have he : (U.erase i).card = (Y.erase a).card+1 := by
        rw [card_erase_of_mem hi,card_erase_of_mem ha,hs]
        have hp := card_pos.mpr hy
        omega
      have hk := ih _ (erase_ssubset ha) h0 he
      obtain ⟨R,hR,hv,hf⟩ := pivot (D.units i) (D.ins a).1 (D.line i a)
      apply hk.transport R hR
      intro x
      have hA : sample A (Y.erase a) (R x) = sample A (Y.erase a) x := by
        apply sum_congr rfl
        intro p hp
        exact congrArg (· ^ 2) (hf _ (D.far i a p (h2 p hp)) x)
      have hC : sample C (U.erase i) (R x) = sample C (U.erase i) x := by
        apply sum_congr rfl
        intro j hj
        exact congrArg (· ^ 2) (hf _ (D.factor a (h1 j hj)).2 x)
      rw [slack,slack,hA,hC,hv,remove (A:=A) a ha x,remove (A:=C) i hi x]
      ring
    have he := not_nonempty_iff_eq_empty.mp hy
    subst Y
    rw [card_empty,zero_add] at hs
    obtain ⟨i,rfl⟩ := card_eq_one.mp hs
    have hf : slack A C {i} ∅ = fun x => x ⬝ᵥ x - (C i ⬝ᵥ x)^2 := by
      ext x
      simp only [slack,sample,sum_empty,add_zero,sum_singleton]
      rfl
    rw [hf]
    exact unit_sharp _ (D.units i)

#print axioms Base.sharp
end RA18.Cuts

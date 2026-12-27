module
public import RA18.SplitMatch
@[expose] public section
/-! Orientation of the rows in a quartet. -/
open Matrix Finset
open scoped Classical
noncomputable section
namespace RA18.Cuts
open Contact Complete
variable {r : ℕ}
local notation "V" => (Fin r → ℝ)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Frame ι r} {S : Finset ι} {w : ι → ℝ}
variable {B C : Frame (↥S) r} {b : ↥S → ℝ}
variable {i j k l : ↥S} {p : ι}

omit [Fintype ι] [DecidableEq ι] in
lemma Base.factor (D : Base A S B C b) (p : ι)
    (h : coord B (A p) i ≠ coord B (A p) j) :
    C i ⬝ᵥ C j < 0 ∧ C i ⬝ᵥ C j = (C i ⬝ᵥ A p)*(C j ⬝ᵥ A p) := by
  have h1 := D.simple.obt i j (ne_of_apply_ne _ h)
  have h2 := D.simple.cross (D.ins p) i j h
  simp only [D.repr,smul_dotProduct,dotProduct_smul,smul_eq_mul] at h1 h2
  have hb := mul_pos (D.pos i) (D.pos j)
  refine ⟨neg_of_mul_neg_left ?_ hb.le,mul_left_cancel₀ hb.ne' ?_⟩
  · linarith only [h1]
  linarith only [h2]

lemma oriented {a b c d u : Fin r → ℝ} (hu : u ⬝ᵥ u = 1)
    (ac : a ⬝ᵥ c < 0 ∧ a ⬝ᵥ c = (a ⬝ᵥ u)*(c ⬝ᵥ u))
    (ad : a ⬝ᵥ d < 0 ∧ a ⬝ᵥ d = (a ⬝ᵥ u)*(d ⬝ᵥ u))
    (bc : b ⬝ᵥ c < 0 ∧ b ⬝ᵥ c = (b ⬝ᵥ u)*(c ⬝ᵥ u))
    (bd : b ⬝ᵥ d < 0 ∧ b ⬝ᵥ d = (b ⬝ᵥ u)*(d ⬝ᵥ u))
    (ha : 0 < a ⬝ᵥ u) : Pattern a b c d u := by
  have hc : c ⬝ᵥ u < 0 := neg_of_mul_neg_right (ac.2 ▸ ac.1) ha.le
  have hd : d ⬝ᵥ u < 0 := neg_of_mul_neg_right (ad.2 ▸ ad.1) ha.le
  have hb : 0 < b ⬝ᵥ u := by
    by_contra! h
    exact bc.1.not_ge (bc.2.symm ▸ mul_nonneg_of_nonpos_of_nonpos h hc.le)
  exact ⟨hu,ha,hb,hc,hd,ac.2,ad.2,bc.2,bd.2⟩

omit [Fintype ι] [DecidableEq ι] in
lemma Base.pattern (D : Base A S B C b) (h : Apart (coord B (A p)) i j k l) :
    ∃ y : V, Pattern (C i) (C j) (C k) (C l) y ∧
      ∀ x, (y ⬝ᵥ x)^2 = (A p ⬝ᵥ x)^2 := by
  have ac := D.factor p h.2.2
  have ad := D.factor p (show coord B (A p) i ≠ coord B (A p) l by rw [← h.2.1];exact h.2.2)
  have bc := D.factor p (show coord B (A p) j ≠ coord B (A p) k by rw [← h.1];exact h.2.2)
  have bd := D.factor p (show coord B (A p) j ≠ coord B (A p) l by rw [← h.1,← h.2.1];exact h.2.2)
  have he := (D.ins p).1
  by_cases ha : 0 < C i ⬝ᵥ A p
  · exact ⟨A p,oriented he ac ad bc bd ha,fun x => rfl⟩
  have hn : C i ⬝ᵥ A p ≠ 0 := left_ne_zero_of_mul ((ac.2.symm.trans_lt ac.1).ne)
  refine ⟨- A p,oriented ?_ ?_ ?_ ?_ ?_ ?_,fun x => by simp⟩
  · simpa using he
  · simpa using ac
  · simpa using ad
  · simpa using bc
  · simpa using bd
  simpa using (lt_of_le_of_ne (not_lt.mp ha) hn)

omit [Fintype ι] [DecidableEq ι] in
lemma Base.outside (D : Base A S B C b) (h : Apart (coord B (A p)) i j k l)
    (hij : i ≠ j) (hkl : k ≠ l) : p ∉ S := by
  have hi := ne_of_apply_ne _ h.2.2
  have hj := ne_of_apply_ne (coord B (A p)) (show coord B (A p) j ≠ coord B (A p) l
    by rw [← h.1,← h.2.1]; exact h.2.2)
  obtain ⟨x,hx⟩ := D.simple.probe i k hi
  obtain ⟨u,hu⟩ := D.simple.probe j l hj
  intro hp
  have he := D.disjoint hx hu hij
    (ne_of_apply_ne (coord B (A p)) (show coord B (A p) k ≠ coord B (A p) j by rw [← h.1];exact h.2.2.symm))
    (ne_of_apply_ne (coord B (A p)) (show coord B (A p) i ≠ coord B (A p) l by rw [← h.2.1];exact h.2.2))
    hkl p hp
  rw [hx.diff D.simple hi,hu.diff D.simple hj,← h.1,← h.2.1,← sq] at he
  exact (pow_ne_zero 2 (sub_ne_zero.mpr h.2.2)) he

end RA18.Cuts

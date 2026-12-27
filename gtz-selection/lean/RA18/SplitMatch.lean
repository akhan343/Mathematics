module
public import RA18.SplitBase
@[expose] public section
/-! Crossing cut directions force a third orientation by the polarization
of the identity for the weighted target. -/
open Matrix Finset
open scoped Classical
noncomputable section
namespace RA18.Cuts
open Contact Complete
variable {r : ℕ}
local notation "V" => (Fin r → ℝ)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Frame ι r} {S : Finset ι} {w : ι → ℝ}
variable {B C : Frame (↥S) r} {b : ↥S → ℝ}

def Apart {α : Type} (f : α → ℝ) (i j k l : α) :=
  f i = f j ∧ f k = f l ∧ f i ≠ f k

lemma opposite_cut {α : Type} [Fintype α] {L : Frame α r} (H : Simple L)
    {y : Fin r → ℝ} (h : Inserts L y) (i j k l : α)
    (hs : (coord L y i - coord L y j) * (coord L y k - coord L y l) < 0) :
    Apart (coord L y) i l j k := by
  let f := coord L y
  have hi : f i ≠ f j := by
    intro e
    change (f i - f j)*(f k - f l) < 0 at hs
    simp [e] at hs
  rcases H.two h i j k hi with e|e <;> rcases H.two h i j l hi with u|u
  all_goals change (f i - f j)*(f k - f l) < 0 at hs
  all_goals change f k = _ at e; change f l = _ at u
  all_goals unfold f at *
  · simp [e,u] at hs
  · rw [e,u,← sq] at hs;exact False.elim ((sq_nonneg _).not_gt hs)
  · exact ⟨u.symm,e.symm,hi⟩
  simp [e,u] at hs

variable {i j k l : ↥S} {x u : Fin r → ℝ}

omit [Fintype ι] [DecidableEq ι] in
lemma Base.vanish (D : Base A S B C b) (a : ↥S) (x : V)
    (hv : B a ⬝ᵥ x = 0) : A a.val ⬝ᵥ x = 0 := by
  rw [D.repr,smul_dotProduct,smul_eq_mul] at hv
  apply sq_eq_zero_iff.mp
  rw [← D.energy,(mul_eq_zero.mp hv).resolve_left (D.pos a).ne']
  norm_num

omit [Fintype ι] [DecidableEq ι] in
lemma Base.disjoint (D : Base A S B C b) (hx : Probe B i j x) (hu : Probe B k l u)
    (hik : i ≠ k) (hjk : j ≠ k) (hil : i ≠ l) (hjl : j ≠ l) (a : ι) (ha : a ∈ S) :
    (A a ⬝ᵥ x)*(A a ⬝ᵥ u) = 0 := by
  by_cases hi : (⟨a,ha⟩ : ↥S) = i
  · exact mul_eq_zero_of_right _ (D.vanish ⟨a,ha⟩ u (by rw [hi];exact hu.2.2 i hik hil))
  by_cases hj : (⟨a,ha⟩ : ↥S) = j
  · exact mul_eq_zero_of_right _ (D.vanish ⟨a,ha⟩ u (by rw [hj];exact hu.2.2 j hjk hjl))
  exact mul_eq_zero_of_left (D.vanish ⟨a,ha⟩ x (hx.2.2 _ hi hj)) _

omit [DecidableEq ι] in
lemma polarized (he : IdentityGap A w S) (x u : V) :
    ∑ a ∈ S, (A a ⬝ᵥ x)*(A a ⬝ᵥ u) -
       ∑ a, w a * ((A a ⬝ᵥ x)*(A a ⬝ᵥ u)) = x ⬝ᵥ u := by
  have hp := he (x+u)
  have hx := he x
  have hu := he u
  simp only [sample,Contact.cost,mulVec_add,Pi.add_apply,add_sq,add_dotProduct,
    dotProduct_add,dotProduct_comm u x,mul_add,sum_add_distrib] at hp hx hu
  have h1 : (∑ a ∈ S, 2*(A *ᵥ x) a*(A *ᵥ u) a) =
      2*∑ a ∈ S, (A a ⬝ᵥ x)*(A a ⬝ᵥ u) := by
    rw [mul_sum];exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  have h2 : (∑ a, w a * (2*(A *ᵥ x) a*(A *ᵥ u) a)) =
      2*∑ a, w a * ((A a ⬝ᵥ x)*(A a ⬝ᵥ u)) := by
    rw [mul_sum];exact sum_congr rfl fun _ _ => by rw [mul_assoc,mul_left_comm];rfl
  linarith only [hp,hx,hu,h1,h2]

omit [DecidableEq ι] in
lemma Base.third (D : Base A S B C b) (hw : ∀ a, 0 < w a)
    (he : IdentityGap A w S) {p q : ι}
    (hp : Apart (coord B (A p)) i j k l)
    (hq : Apart (coord B (A q)) i k j l) :
    ∃ t, Apart (coord B (A t)) i l j k := by
  have hij := ne_of_apply_ne _ hq.2.2
  have hkl : k ≠ l := ne_of_apply_ne (coord B (A q)) (by rw [← hq.1,← hq.2.1];exact hq.2.2)
  obtain ⟨x,hx⟩ := D.simple.probe i j hij
  obtain ⟨u,hu⟩ := D.simple.probe k l hkl
  have h0 := D.simple.perp (D.ins p) hx hu hij hkl hp.1 hp.2.1 hp.2.2
  have h1 := polarized he x u
  rw [sum_eq_zero (fun a ha => D.disjoint hx hu (ne_of_apply_ne _ hp.2.2)
    (ne_of_apply_ne _ (hp.1 ▸ hp.2.2 : coord B (A p) j ≠ coord B (A p) k))
    (ne_of_apply_ne _ (hp.2.1 ▸ hp.2.2 : coord B (A p) i ≠ coord B (A p) l))
    (ne_of_apply_ne _ (show coord B (A p) j ≠ coord B (A p) l by rw [← hp.1,← hp.2.1]; exact hp.2.2))
    a ha),h0,zero_sub,neg_eq_zero] at h1
  by_contra! hn
  have hnn (a : ι) : 0 ≤ (A a ⬝ᵥ x)*(A a ⬝ᵥ u) := by
    rw [hx.diff D.simple hij,hu.diff D.simple hkl]
    exact le_of_not_gt (fun hs => hn a (opposite_cut D.simple (D.ins a) i j k l hs))
  have hpos : 0 < (A q ⬝ᵥ x)*(A q ⬝ᵥ u) := by
    rw [hx.diff D.simple hij,hu.diff D.simple hkl,← hq.1,← hq.2.1,← sq]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr hq.2.2)
  exact (sum_pos' (fun a _ => mul_nonneg (hw a).le (hnn a))
    ⟨q,mem_univ _,mul_pos (hw q) hpos⟩).ne' h1

end RA18.Cuts

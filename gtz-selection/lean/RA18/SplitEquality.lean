module
public import RA18.SplitSelection
@[expose] public section
/-! Classification when r+1 deletions achieve the bound at mass one. -/
open Matrix Finset
open scoped Classical
noncomputable section
namespace RA18.Cuts
open Contact Complete
variable {r : ℕ}
local notation "V" => (Fin r → ℝ)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Frame ι r} {S : Finset ι} {w : ι → ℝ}
variable {B C : Frame (↥S) r} {b : ↥S → ℝ}

def TreeForm (A : Frame ι r) (w : ι → ℝ) (S : Finset ι) :=
  ∃ R : Matrix (Fin r) (Fin r) ℝ, IsUnit R.det ∧
    IdentityGap (A * R⁻¹) w S ∧ ∃ B C b, Base (A * R⁻¹) S B C b ∧ Compatible (A * R⁻¹) B

theorem TreeForm.all_bases (D : TreeForm A w S) (L : Finset ι) (hl : L.card = r)
    (hb : RowBasis A L) : Sharp (fun x => sample A L x - Contact.cost A w x) := by
  obtain ⟨R,hR,he,_,_,_,h,H⟩ := D
  exact Base.raw hR h he H hl hb

theorem complete_iff (hw : ∀ i, 0 < w i) (hm : mass w = 1)
    (hp : ∀ x, x ≠ 0 → 0 < Contact.cost A w x)
    (hs : S.card = r+1) (hc : GoodDeletions A w S) :
    Feasible A w ↔ TreeForm A w S := by
  refine ⟨fun h => (equality h hw hp hs hc).2.1,fun D => ⟨fun i => (hw i).le,hm.le,?_⟩⟩
  intro L
  by_cases hb : RowBasis A L.val
  · obtain ⟨z,hz,he⟩ := (D.all_bases _ L.property hb).2
    exact ⟨z,hz,(sub_eq_zero.mp ((he z).mpr ⟨1,(one_smul ℝ z).symm⟩)).le⟩
  unfold RowBasis at hb
  push Not at hb
  obtain ⟨x,hx,h⟩ := hb
  refine ⟨x,hx,?_⟩
  have hz : sample A L.val x = 0 := sum_eq_zero fun i hi => by
    change (A i ⬝ᵥ x)^2 = 0;rw [h i hi];norm_num
  rw [hz]
  exact (hp x hx).le

theorem complete_all (hf : Feasible A w) (hw : ∀ i, 0 < w i)
    (hp : ∀ x, x ≠ 0 → 0 < Contact.cost A w x)
    (hs : S.card = r+1) (hc : GoodDeletions A w S) :
    mass w = 1 ∧ TreeForm A w S ∧
    (∀ L : Finset ι, Lines A L → L.card + 1 ≤ 2*r) ∧
    ∀ T : Finset ι, T.card = r → RowBasis A T →
      Sharp (fun x => sample A T x - Contact.cost A w x) := by
  obtain ⟨hm,D,h⟩ := equality hf hw hp hs hc
  exact ⟨hm,D,h,TreeForm.all_bases D⟩

#print axioms TreeForm.all_bases
#print axioms complete_iff
#print axioms complete_all
end RA18.Cuts

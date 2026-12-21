module
public import SP03.RecycleRows

/-! A stopping rule using arbitrary certified rows and their first prolongation.
Only consequences of degree at most d+1 need to be prolonged. -/
@[expose] public section
noncomputable section
namespace SP03.Window
open MvPolynomial Module Submodule Certificate
variable {ι ρ K : Type} [Field K] {p : ρ → P ι K} {d h s : ℕ} {B R : Space ι K}

theorem enlarged [Fintype ι] (small : R ≤ words ι K (d+1))
    (base : rows p 0 ≤ R) (valid : R ≤ relations p) :
    ∃ (n : ℕ) (q : Fin n → P ι K), rows q 0=R ∧
      Ideal.span (Set.range q)=Ideal.span (Set.range p) := by
  let : Module.Finite K R := Module.Finite.iff_fg.mpr ((fg_words _).of_le small)
  let b := Module.finBasis K R
  let q := R.subtype ∘ b
  have e : rows q 0=R := by
    change span K (Set.range (R.subtype ∘ b))=R
    rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top,Submodule.range_subtype]
  refine ⟨_,q,e,le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)⟩
  · rintro _ ⟨i,rfl⟩
    exact valid (b i).property
  rintro _ ⟨i,rfl⟩
  exact rows_le q 0 (e.symm ▸ base (base_row i 0))

theorem prolonged [Fintype ι] (small : R ≤ words ι K (d+1))
    (base : rows p 0 ≤ R) (valid : R ≤ relations p)
    (t : gain (words ι K (d+1)) R=gain (words ι K d) (grow R)) :
    Module.Finite K (Alg p) ∧ finrank K (Alg p)=gain (words ι K d) (grow R) := by
  obtain ⟨n,q,e,j⟩ := enlarged small base valid
  have w : ∀ i, q i ∈ words ι K (d+2) := fun i =>
    increasing _ (Nat.le_succ (d+1)) (small (e ▸ base_row i 0))
  have ht : increment q (d+1) 0=increment q d (0+1) := by
    rw [increment,increment,show rows q (0+1)=grow (rows q 0) from rfl,e]
    exact t
  have v := sound w ht
  rw [increment,show rows q (0+1)=grow (rows q 0) from rfl,e] at v
  unfold Alg at v ⊢
  rw [j] at v
  exact v

def cut (p : ρ → P ι K) (d s h : ℕ) : Space ι K :=
  words ι K (d+1) ⊓ recycle p s h

def leftScore (p : ρ → P ι K) (d s h : ℕ) := gain (words ι K (d+1)) (cut p d s h)
def rightScore (p : ρ → P ι K) (d s h : ℕ) := gain (words ι K d) (grow (cut p d s h))

theorem cut_valid (p : ρ → P ι K) (d s h : ℕ) :
    cut p d s h ≤ relations p := inf_le_right.trans (recycle_valid _ _ _)

theorem cut_base (p : ρ → P ι K) (d s h : ℕ) (deg : ∀ i, p i ∈ words ι K (d+1)) :
    rows p 0 ≤ cut p d s h := by
  refine le_inf ?_ (recycle_increasing p s (Nat.zero_le h))
  change span K (Set.range p) ≤ _
  exact span_le.mpr (by rintro _ ⟨i,rfl⟩; exact deg i)

theorem recycled_exact [Fintype ι] (deg : ∀ i, p i ∈ words ι K (d+1))
    (t : leftScore p d s h=rightScore p d s h) :
    finrank K (Alg p)=rightScore p d s h :=
  (prolonged inf_le_left (cut_base p d s h deg) (cut_valid _ _ _ _) t).2

theorem captures [Fintype ι] [Fintype ρ] (p : ρ → P ι K) (d : ℕ) :
    ∃ a, ∀ s ≥ a, ∃ b, ∀ h ≥ b, cut p d s h=words ι K (d+1) ⊓ relations p := by
  obtain ⟨a,w⟩ := recycle_covers p (d+1)
  refine ⟨a,fun s l => ?_⟩
  obtain ⟨b,k⟩ := w s l
  exact ⟨b,fun h r => le_antisymm (le_inf inf_le_left (cut_valid _ _ _ _))
    (le_inf inf_le_left (k h r))⟩

end SP03.Window
end

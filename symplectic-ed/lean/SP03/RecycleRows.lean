module
public import SP03.GenericRanks

/-! A degree cutoff may be kept fixed while new low-degree relations are
multiplied again. The equations and variables have distinct index types. -/
@[expose] public section
noncomputable section
namespace SP03.Window
open MvPolynomial Module Submodule Certificate
variable {ι ρ K : Type} [Field K] {p : ρ → P ι K} {d h s : ℕ} {B R : Space ι K}

def refineRows (R : Space ι K) (s : ℕ) := R ⊔ grow (R ⊓ words ι K s)
def recycle (p : ρ → P ι K) (s : ℕ) : ℕ → Space ι K
  | 0 => rows p 0
  | l+1 => refineRows (recycle p s l) s

theorem grow_mono (a : R ≤ B) : grow R ≤ grow B := by
  refine grow_le (a.trans le_sup_left) ?_
  intro i x h
  exact times (n:=0) (U:=B) (a h) i

theorem recycle_increasing (p : ρ → P ι K) (s : ℕ) : Monotone (recycle p s) :=
  monotone_nat_of_le_succ fun n => by rw [recycle]; exact le_sup_left

theorem recycle_valid (p : ρ → P ι K) (s h : ℕ) : recycle p s h ≤ relations p := by
  induction h with
  | zero => exact rows_le p 0
  | succ n ih =>
    have u : recycle p s n ⊓ words ι K s ≤ relations p := inf_le_left.trans ih
    exact sup_le ih (grow_le u (fun _ _ hx => Ideal.mul_mem_left _ _ (u hx)))

theorem recycle_bound (p : ρ → P ι K) (s h : ℕ) (v : rows p 0 ≤ words ι K (s+1)) :
    recycle p s h ≤ words ι K (s+1) := by
  induction h with
  | zero => exact v
  | succ n ih => exact sup_le ih (grow_mono (B:=words ι K s) inf_le_right)

theorem recycle_contains (p : ρ → P ι K) (s h : ℕ) (v : rows p h ≤ words ι K s) :
    rows p h ≤ recycle p s h := by
  induction h with
  | zero => exact le_rfl
  | succ n ih =>
    have a : rows p n ≤ words ι K s := (increasing _ (Nat.le_succ _)).trans v
    exact (grow_mono (le_inf (ih a) a)).trans le_sup_right

theorem recycle_stops [Fintype ι] (p : ρ → P ι K) (s : ℕ) (v : rows p 0 ≤ words ι K (s+1)) :
    ∃ h, ∀ k ≥ h, recycle p s k=recycle p s h := by
  have u : ⨆ h, recycle p s h ≤ words ι K (s+1) :=
    iSup_le fun h => recycle_bound p s h v
  obtain ⟨h,l⟩ := truncate (recycle_increasing p s) ((fg_words _).of_le u) le_rfl
  exact ⟨h,fun k w => le_antisymm ((le_iSup (recycle p s) k).trans l) (recycle_increasing p s w)⟩

theorem recycle_covers [Fintype ι] [Fintype ρ] (p : ρ → P ι K) (d : ℕ) :
    ∃ a, ∀ s ≥ a, ∃ b, ∀ h ≥ b, words ι K d ⊓ relations p ≤ recycle p s h := by
  obtain ⟨b,w⟩ := truncate (f:=rows p) (increasing _)
    ((fg_words (ι:=ι) (K:=K) d).of_le (inf_le_left (b:=relations p)))
    (by rw [rows_all]; exact inf_le_right)
  obtain ⟨a,u⟩ := truncate (f:=words ι K) (increasing _) (fg_rows (p:=p) b)
    (by rw [words_all]; exact le_top)
  exact ⟨a,fun s v => ⟨b,fun h l => w.trans ((recycle_contains p s b
    (u.trans (increasing _ v))).trans (recycle_increasing p s l))⟩⟩

end SP03.Window
end

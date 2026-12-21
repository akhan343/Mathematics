module
public import SP03.RecycleTest

/-! Eventual success when the cutoff and then the number of rounds are increased. -/
@[expose] public section
noncomputable section
namespace SP03.Window
open MvPolynomial Module Submodule Certificate
variable {ι ρ K : Type} [Field K] {p : ρ → P ι K} {d h s : ℕ} {B R : Space ι K}

theorem gain_quotient [Fintype ι] (a : Disjoint B (relations p)) (b : B ⊔ relations p=⊤)
    (small : B ≤ words ι K d) (val : R ≤ relations p) (cover : words ι K d ⊓ relations p ≤ R)
    (fin : R.FG) : gain (words ι K d) R=finrank K (Alg p) := by
  let : Module.Finite K (words ι K d) := Module.Finite.iff_fg.mpr (fg_words _)
  let : Module.Finite K R := Module.Finite.iff_fg.mpr fin
  obtain ⟨e⟩ := complement a b
  have l : words ι K d ≤ B ⊔ R := by
    have u := sup_inf_assoc_of_le (relations p) small
    rw [b,top_inf_eq,inf_comm] at u
    exact u.le.trans (sup_le_sup le_rfl cover)
  exact (of_span small (a.mono_right val) l).trans e.finrank_eq

theorem recycled_final [Fintype ι] [Fintype ρ] (p : ρ → P ι K) [Module.Finite K (Alg p)] :
    ∃ d₀, ∀ d ≥ d₀, (∀ i, p i ∈ words ι K (d+1)) ∧
      ∃ s₀, ∀ s ≥ s₀, ∃ h₀, ∀ h ≥ h₀,
        leftScore p d s h=finrank K (Alg p) ∧ rightScore p d s h=finrank K (Alg p) := by
  obtain ⟨B,c⟩ := (relations p).exists_isCompl
  obtain ⟨e⟩ := complement c.symm.disjoint c.symm.sup_eq_top
  have f : B.FG := Module.Finite.iff_fg.mp (Module.Finite.of_injective e.toLinearMap e.injective)
  obtain ⟨l,k⟩ := truncate (f:=words ι K) (increasing _) (f.sup (fg_rows (p:=p) 0))
    (by rw [words_all]; exact le_top)
  refine ⟨l,fun d ad => ?_⟩
  have small : B ≤ words ι K d := le_sup_left.trans (k.trans (increasing _ ad))
  have st : words ι K d ≤ words ι K (d+1) := increasing _ (Nat.le_succ _)
  refine ⟨fun i => st (increasing _ ad (k (mem_sup_right (base_row i 0)))),?_⟩
  obtain ⟨a,q⟩ := captures p d
  refine ⟨a,fun s u => ?_⟩
  obtain ⟨b,z⟩ := q s u
  refine ⟨b,fun h w => ?_⟩
  have v := cut_valid p d s h
  have g : (cut p d s h).FG := (fg_words (d+1)).of_le inf_le_left
  have r : grow (cut p d s h) ≤ relations p :=
    grow_le v fun _ _ hx => Ideal.mul_mem_left _ _ (v hx)
  have n : words ι K d ⊓ relations p ≤ grow (cut p d s h) := by
    rw [z h w]
    exact (inf_le_inf st le_rfl).trans le_sup_left
  exact ⟨gain_quotient c.symm.disjoint c.symm.sup_eq_top (small.trans st) v (z h w).ge g,
    gain_quotient c.symm.disjoint c.symm.sup_eq_top small r n (fg_steps g 1)⟩

theorem recycled_iff [Fintype ι] [Fintype ρ] (p : ρ → P ι K) [Module.Finite K (Alg p)] (n : ℕ) :
    finrank K (Alg p)=n ↔ ∃ d s h, (∀ i, p i ∈ words ι K (d+1)) ∧
      leftScore p d s h=n ∧ rightScore p d s h=n := by
  constructor
  · intro v
    obtain ⟨d,q⟩ := recycled_final p
    obtain ⟨t,s,z⟩ := q d le_rfl
    obtain ⟨h,w⟩ := z s le_rfl
    obtain ⟨a,b⟩ := w h le_rfl
    exact ⟨d,s,h,t,a.trans v,b.trans v⟩
  rintro ⟨d,s,h,t,a,b⟩
  exact (recycled_exact t (a.trans b.symm)).trans b

end SP03.Window
end

module
public import SP03.FlagProjective

/-! Signed choices of extra coordinates. The same cross condition applies to both tensor factors. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags
open Matrix Pencil
variable {m n : ℕ} {U Z : ComplexMat m}

def admissible (k : ℕ) (s t : Finset (Idx n)) : Prop :=
  s.card=k ∧ t.card=k ∧ (∀ i ∈ s, i.swap ∉ s) ∧ (∀ i ∈ t, i.swap ∉ t) ∧
    (∀ i ∈ s, i.swap ∉ t)

def options (n k : ℕ) :=
  (Finset.univ : Finset (Idx n)).powersetCard k |>.filter fun s => ∀ i ∈ s, i.swap ∉ s

def lists (n k : ℕ) :=
  ((options n k) ×ˢ (options n k)).filter fun a => ∀ i ∈ a.1, i.swap ∉ a.2

theorem allowed {s t : Finset (Idx n)} {k} :
    (s,t) ∈ lists n k ↔ admissible k s t := by
  simp only [lists,options,Finset.mem_filter,Finset.mem_product,Finset.mem_powersetCard,
    Finset.subset_univ,true_and,admissible]
  tauto

def sizes (r : ℕ) :=
  (List.range r).map fun j => (lists (4-(j+1)) (r-(j+1))).card

theorem counts : sizes 3=[60,12,1] ∧ sizes 4=[8,4,2,1] := by decide +kernel

theorem std_zero (i j : Idx n) : std n ℂ i j=0 ↔ j≠i.swap := by
  rcases i with i|i <;> rcases j with j|j <;> simp [std_blocks,Matrix.one_apply,eq_comm]

theorem jd_zero {d : Fin n → ℂ} (g : good d) (i j : Idx n) :
    jd d i j=0 ↔ j≠i.swap := by
  rw [jd,paired_diag,Matrix.mul_diagonal,mul_eq_zero,std_zero]
  simp [g.2]

def nullOn (A : ComplexMat n) (s t : Finset (Idx n)) :=
  ∀ i ∈ s, ∀ j ∈ t, A i j=0

theorem opp {A : ComplexMat n} (h : ∀ i j, A i j=0 ↔ j≠i.swap)
    (s t : Finset (Idx n)) :
    nullOn A s t ↔ ∀ i ∈ s, i.swap ∉ t := by
  constructor
  · intro g i b e; exact (h _ _ |>.mp (g i b _ e)) rfl
  · intro g i b j e
    exact (h _ _).mpr (fun r => g i b (r ▸ e))

def tests (U Z : ComplexMat m) (L R : Rect m n ℂ) (k : ℕ)
    (s t : Finset (Idx n)) : Prop :=
  s.card=k ∧ t.card=k ∧ nullOn (Lᵀ*std m ℂ*L) s s ∧ nullOn (Rᵀ*std m ℂ*R) t t ∧
    nullOn (Lᵀ*(U-Z)*R) s t

theorem tests_eq {L R : Rect m n ℂ} {d} (v : Adapted U Z L R d)
    (k : ℕ) (s t : Finset (Idx n)) :
    tests U Z L R k s t ↔ (s,t) ∈ lists n k := by
  have ng : ∀ i j, (-jd d) i j=0 ↔ j≠i.swap := by
    intro i j; rw [Matrix.neg_apply,neg_eq_zero,jd_zero v.simple]
  rw [tests,v.lgram,v.rgram,v.residual,opp (jd_zero v.simple),opp std_zero,
    opp ng,allowed,admissible]

end SP03.Series.Flags
end

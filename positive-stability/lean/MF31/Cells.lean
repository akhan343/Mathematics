module

public import MF31.GenDomain

@[expose] public section
namespace MF31.Cube
noncomputable section
open Function
open CharTwo
variable {m : ℕ}

abbrev Bit := ZMod 2
abbrev Axis (m : ℕ) := Fin (m+2)
abbrev Seg := ℝ × ℝ
abbrev Cell (m : ℕ) := (Axis m) → Seg
abbrev Co (m : ℕ) := (Cell m) → Bit

def lo (x : Seg) : Seg := (x.1,x.1)
def hi (x : Seg) : Seg := (x.2,x.2)
def mid (x : Seg) := (x.1 + x.2) / 2
def ctr (c : (Cell m)) : (Point m) := fun i => mid (c i)
def tr (i : (Axis m)) (g : Seg → Seg) (c : (Cell m)) : (Cell m) := update c i (g (c i))
@[simp] theorem tr_self (i : (Axis m)) (g : Seg → Seg) (c : (Cell m)) : tr i g c i = g (c i) :=
  update_self .. 
@[simp] theorem tr_other {i j : (Axis m)} (h : j ≠ i) (g : Seg → Seg) (c : (Cell m)) :
    tr i g c j = c j := update_of_ne h ..
theorem tr_comm {i j : (Axis m)} (h : i ≠ j) (g f : Seg → Seg) (c : (Cell m)) :
    tr i g (tr j f c) = tr j f (tr i g c) := by
  simp only [tr, update_of_ne h, update_of_ne h.symm, update_comm h]
def d (i : (Axis m)) (f : (Co m)) (c : (Cell m)) := f (tr i lo c) + f (tr i hi c)
def D (f : (Co m)) (c : (Cell m)) := ∑ i, d i f c

theorem d_same (i : (Axis m)) (f : (Co m)) (c : (Cell m)) : d i (d i f) c = 0 := by
  simp [d, tr, lo, hi, CharTwo.add_self_eq_zero]
theorem d_comm (i j : (Axis m)) (f : (Co m)) (c : (Cell m)) : d i (d j f) c = d j (d i f) c := by
  by_cases h : j = i
  · subst j; rfl
  simp only [d, tr_comm h]
  ac_rfl

theorem DD (f : (Co m)) (c : (Cell m)) : D (D f) c = 0 := by
  have eq : D (D f) c = ∑ ij : (Axis m) × (Axis m), d ij.1 (d ij.2 f) c := by
    simp only [Fintype.sum_prod_type, D, d, Finset.sum_add_distrib]
  rw [eq]
  apply Finset.sum_involution (fun ij _ => ij.swap)
  · rintro ⟨i,j⟩ _
    exact (congrArg (_ + ·) (d_comm j i f c)).trans (CharTwo.add_self_eq_zero _)
  · rintro ⟨i,j⟩ _ h he
    have : j = i := congrArg Prod.fst he
    subst j
    exact h (d_same i f c)
  · simp
  · simp

def negSeg (x : Seg) : Seg := (-x.2,-x.1)
def flipC (c : (Cell m)) : (Cell m) := fun i => if i.val < m then negSeg (c i) else c i
theorem ctr_flip (c : (Cell m)) : ctr (flipC c) = rev (ctr c) := by
  ext i
  simp only [ctr, rev, flipC]
  split <;> simp [mid, negSeg]; ring

theorem flip_tr (c : (Cell m)) (i : (Axis m)) (g f : Seg → Seg)
    (h : ∀ x, negSeg (g x) = f (negSeg x)) :
    flipC (tr i g c) = tr i (if i.val < m then f else g) (flipC c) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [tr_self, flipC]
    split <;> simp [h]
  · rw [tr_other hj]
    simp [flipC, hj]

theorem D_flip (f : (Co m)) (c : (Cell m)) : D (f ∘ flipC) c = D f (flipC c) := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [d, comp_apply, flip_tr c i lo hi (by intro; rfl),
    flip_tr c i hi lo (by intro; rfl)]
  split <;> simp [add_comm]

def left (x : Seg) : Seg := (x.1,(2*x.1+x.2)/3)
def inner (x : Seg) : Seg := ((2*x.1+x.2)/3,(x.1+2*x.2)/3)
def right (x : Seg) : Seg := ((x.1+2*x.2)/3,x.2)
def R (i : (Axis m)) (f : (Co m)) (c : (Cell m)) : Bit :=
  f (tr i left c) + f (tr i inner c) + f (tr i right c)

theorem R_flip (i : (Axis m)) (f : (Co m)) : R i (f ∘ flipC) = R i f ∘ flipC := by
  funext c
  simp only [R, comp_apply, flip_tr c i left right (by intro; ext <;> simp [negSeg,left,right]; ring),
    flip_tr c i right left (by intro; ext <;> simp [negSeg,left,right]; ring),
    flip_tr c i inner inner (by intro; ext <;> simp [negSeg,inner] <;> ring)]
  split <;> ac_rfl

theorem d_R (i j : (Axis m)) (f : (Co m)) (c : (Cell m)) : d i (R j f) c = R j (d i f) c := by
  by_cases h : j = i
  · subst j
    have a (x : ℝ) : (2*x+x)/3 = x := by ring
    have b (x : ℝ) : (x+2*x)/3 = x := by ring
    simp only [d, R, tr, update_self, update_idem, left, right, inner, lo, hi,a,b]
    grind
  simp only [d, R, tr_comm h]
  ac_rfl

theorem D_R (i : (Axis m)) (f : (Co m)) : D (R i f) = R i (D f) := by
  funext c
  simp only [D, d_R, R, Finset.sum_add_distrib]

def refineAll (l : List (Axis m)) (f : (Co m)) : (Co m) := l.foldr R f
def mesh : ℕ → (Co m) → (Co m)
  | 0, f => f
  | n+1, f => refineAll (List.finRange (m+2)) (mesh n f)

theorem D_mesh (n : ℕ) (f : (Co m)) : D (mesh n f) = mesh n (D f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq (f : Co m) (l : List (Axis m)) : D (refineAll l f) = refineAll l (D f) := by
      induction l with
      | nil => rfl
      | cons i l hl => simp only [refineAll,List.foldr_cons] at hl ⊢; rw [D_R,hl]
    rw [mesh,mesh,eq,ih]

theorem mesh_flip (n : ℕ) (f : (Co m)) : mesh n (f ∘ flipC) = mesh n f ∘ flipC := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq (f : Co m) (l : List (Axis m)) : refineAll l (f ∘ flipC) = refineAll l f ∘ flipC := by
      induction l with
      | nil => rfl
      | cons i l hl => simp only [refineAll,List.foldr_cons] at hl ⊢; rw [hl,R_flip]
    rw [mesh,mesh,ih,eq]

end
end MF31.Cube

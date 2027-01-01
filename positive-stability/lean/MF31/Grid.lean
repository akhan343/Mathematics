module

public import MF31.Cells

@[expose] public section
namespace MF31.Cube
noncomputable section
open Function
open CharTwo
variable {m : ℕ}

def Fits (x : Seg) : Prop := -1 ≤ x.1 ∧ x.1 ≤ x.2 ∧ x.2 ≤ 1
def Inside (c : (Cell m)) := ∀ i, Fits (c i)
def Orderly (x : Seg) := x.2 < 0 ∨ 0 < x.1 ∨ (x.1 = -x.2 ∧ x.1 < 0)
def Good (c : (Cell m)) := Inside c ∧ ∀ i, Orderly (c i)
def Part (x y : Seg) := x.1 ≤ y.1 ∧ y.1 ≤ y.2 ∧ y.2 ≤ x.2
def InCell (p : (Point m)) (c : (Cell m)) := ∀ i, (c i).1 ≤ p i ∧ p i ≤ (c i).2
def Wall (P : (Axis m) → Prop) (c : (Cell m)) := ∃ i, P i ∧ (c i).1 = (c i).2 ∧ |(c i).1| = 1
def Y (i : (Axis m)) := i.val < m
def Z (i : (Axis m)) := m ≤ i.val
def Face (g : Seg → Seg) := g = lo ∨ g = hi
def Third (g : Seg → Seg) := g = left ∨ g = inner ∨ g = right
def Cut (g : Seg → Seg) := Face g ∨ Third g
variable {c : (Cell m)} {g : Seg → Seg} {P : (Axis m) → Prop}

theorem part_tr (h : Inside c) (hg : Cut g) (i j : (Axis m)) :
    Part (c j) (tr i g c j) := by
  have hj := h j
  unfold Fits at hj
  by_cases he : j = i
  · subst i
    rw [tr_self]
    rcases hg with (rfl|rfl)|(rfl|rfl|rfl) <;>
      simp only [Part, lo, hi, left, right, inner] <;> grind
  · rw [tr_other he]
    exact ⟨le_rfl,hj.2.1,le_rfl⟩

theorem Inside.cut (h : Inside c) (hg : Cut g) (i : (Axis m)) : Inside (tr i g c) := by
  intro j
  obtain ⟨a,b,d⟩ := part_tr h hg i j
  exact ⟨(h j).1.trans a,b,d.trans (h j).2.2⟩

theorem Good.cut (h : Good c) (hg : Cut g) (i : (Axis m)) : Good (tr i g c) := by
  refine ⟨h.1.cut hg i, ?_⟩
  intro j
  have hj := h.2 j
  obtain ⟨a,b,d⟩ := part_tr h.1 hg i j
  rcases hj with hl | hr | ⟨he,hn⟩
  · exact Or.inl (d.trans_lt hl)
  · exact Or.inr (Or.inl (hr.trans_le a))
  by_cases hij : j = i
  · subst j
    rw [tr_self]
    rcases hg with (rfl|rfl)|(rfl|rfl|rfl) <;>
      simp only [Orderly, lo, hi, left, right, inner] <;> grind
  rw [tr_other hij]
  exact Or.inr (Or.inr ⟨he,hn⟩)

theorem Wall.cut (h : Wall P c) (hc : Inside c) (hg : Cut g) (i : (Axis m)) : Wall P (tr i g c) := by
  obtain ⟨j,p,e,a⟩ := h
  obtain ⟨b,d,f⟩ := part_tr hc hg i j
  exact ⟨j,p,by linarith,by rw [show (tr i g c j).1 = (c j).1 by linarith, a]⟩

theorem ctr_in (h : Inside c) : InCell (ctr c) c := by
  intro i
  have hi := (h i).2.1
  simp only [ctr,mid]
  constructor <;> linarith

theorem ctr_mem (h : Inside c) : ctr c ∈ box :=
  ⟨fun i => (h i).1.trans (ctr_in h i).1,fun i => (ctr_in h i).2.trans (h i).2.2⟩

theorem Wall.ctr_eq (h : Wall P c) : ∃ i, P i ∧ |ctr c i| = 1 := by
  obtain ⟨i,p,e,a⟩ := h
  exact ⟨i,p,by rw [show ctr c i = (c i).1 by simp only [ctr,mid]; linarith,a]⟩

theorem on_faces {f g : (Co m)} (h : ∀ i b, Face b → f (tr i b c) = g (tr i b c)) :
    D f c = D g c := by
  apply Finset.sum_congr rfl
  intro i _
  rw [d, d, h i lo (.inl rfl),h i hi (.inr rfl)]

theorem D_zero {f : (Co m)} (h : ∀ i b, Face b → f (tr i b c) = 0) : D f c = 0 := by
  exact Finset.sum_eq_zero fun i _ => by rw [d, h i lo (.inl rfl),h i hi (.inr rfl), add_zero]

theorem D_plus {f g k : (Co m)} (h : ∀ i b, Face b → f (tr i b c) + g (tr i b c) = k (tr i b c)) :
    D f c + D g c = D k c := by
  unfold D
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [d,d,d,← h i lo (.inl rfl),← h i hi (.inr rfl)]
  ac_rfl

theorem D_const (x : Bit) (c : (Cell m)) : D (fun _ => x) c = 0 := by
  simp [D,d,CharTwo.add_self_eq_zero]

theorem R_const (x : Bit) (i : (Axis m)) : R i (fun _ => x) = fun _ => x := by
  funext c
  simp [R,CharTwo.add_self_eq_zero]

theorem mesh_const (m : ℕ) (x : Bit) (n : ℕ) : mesh (m:=m) n (fun _ => x) = fun _ => x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq (l : List (Axis m)) : refineAll l (fun _ => x) = fun _ => x := by
      induction l with
      | nil => rfl
      | cons i l hl => simp only [refineAll,List.foldr_cons] at hl ⊢; rw [hl,R_const]
    rw [mesh,ih,eq]

theorem mesh_plus (f g : (Co m)) (n : ℕ) : mesh n (f + g) = mesh n f + mesh n g := by
  have e (i : (Axis m)) (u v : (Co m)) : R i (u+v) = R i u + R i v := by
    funext c
    simp only [R,Pi.add_apply]
    ac_rfl
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq (f g : Co m) (l : List (Axis m)) : refineAll l (f + g) = refineAll l f + refineAll l g := by
      induction l with
      | nil => rfl
      | cons i l hl => simp only [refineAll,List.foldr_cons] at hl ⊢; rw [hl,e]
    rw [mesh,mesh,mesh,ih,eq]

theorem mesh_preserve {Q : (Cell m) → Prop}
    (hq : ∀ c, Q c → ∀ i b, Third b → Q (tr i b c)) {f g : (Co m)}
    (h : ∀ c, Q c → f c = g c) (n : ℕ) : ∀ c, Q c → mesh n f c = mesh n g c := by
  have step (i : (Axis m)) {u v : (Co m)} (e : ∀ c, Q c → u c = v c) :
      ∀ c, Q c → R i u c = R i v c := by
    intro c hc
    rw [R,R,e _ (hq _ hc i left (.inl rfl)),e _ (hq _ hc i inner (.inr (.inl rfl))),
      e _ (hq _ hc i right (.inr (.inr rfl)))]
  induction n with
  | zero => exact h
  | succ n ih =>
    have eq (l : List (Axis m)) : ∀ c, Q c → refineAll l (mesh n f) c = refineAll l (mesh n g) c := by
      induction l with
      | nil => exact ih
      | cons i l hl => exact step i hl
    exact eq _

end
end MF31.Cube

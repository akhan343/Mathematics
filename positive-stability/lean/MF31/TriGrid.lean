module
public import MF31.Oriented
@[expose] public section
namespace MF31.Cube.Ternary
noncomputable section
open Function
variable {m : ℕ}

def cut3 (i : Axis m) (f : Form m) (c : Cell m) : Dual m :=
  if (c i).1 = (c i).2 then f c else
    f (tr i left c) + f (tr i inner c) + f (tr i right c)

theorem commute (i j : Axis m) (f : Form m) : cut3 i (cut3 j f) = cut3 j (cut3 i f) := by
  by_cases h : i = j
  · rw [h]
  funext c
  simp only [cut3,tr_other h,tr_other (Ne.symm h),tr_comm h]
  split_ifs <;> first | rfl | abel

theorem diff_cut (i j : Axis m) (f : Form m) (c : Cell m) :
    diff i (cut3 j f) c = cut3 j (diff i f) c := by
  ext w
  by_cases h : i = j
  · subst j
    by_cases e : (c i).1 = (c i).2
    · simp [diff_apply,cut3,e,tr,lo,hi]
    simp only [cut3,diff_apply,tr_self,lo,hi,↓reduceIte,ite_eq_right e,AddMonoidHom.add_apply]
    simp only [tr,update_self,update_idem,hi,lo,inner,left,right]
    abel
  simp only [diff_apply,cut3,tr_other (Ne.symm h)]
  split <;> first | rfl | (simp only [AddMonoidHom.add_apply,diff_apply,tr_comm h]; abel)

theorem bd_cut (i : Axis m) (f : Form m) : bd (cut3 i f) = cut3 i (bd f) := by
  funext c
  simp only [bd,diff_cut,cut3]
  split <;> simp [Finset.sum_add_distrib]

def applyCuts (l : List (Axis m)) (f : Form m) : Form m := l.foldr cut3 f

theorem apply_perm (f : Form m) {l r : List (Axis m)} (h : List.Perm l r) :
    applyCuts l f = applyCuts r f := by
  induction h with
  | nil => rfl
  | cons i _ ih => exact congrArg (cut3 i) ih
  | swap => exact commute _ _ _
  | trans _ _ e₁ e₂ => exact e₁.trans e₂

def mesh : ℕ → Form m → Form m
  | 0, f => f
  | n+1, f => applyCuts (List.finRange (m+2)) (mesh n f)

theorem bd_mesh (n : ℕ) (f : Form m) : bd (mesh n f) = mesh n (bd f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq (g : Form m) (l : List (Axis m)) : bd (applyCuts l g) = applyCuts l (bd g) := by
      induction l with
      | nil => rfl
      | cons i l hl => simp only [applyCuts,List.foldr_cons] at hl ⊢; rw [bd_cut,hl]
    rw [mesh,mesh,eq,ih]

theorem mesh_sub (n : ℕ) (f g : Form m) : mesh n (f-g) = mesh n f - mesh n g := by
  have step (i : Axis m) (u v : Form m) : cut3 i (u-v) = cut3 i u - cut3 i v := by
    funext c
    simp only [cut3,Pi.sub_apply]
    split <;> abel
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq (u v : Form m) (l : List (Axis m)) :
        applyCuts l (u-v) = applyCuts l u - applyCuts l v := by
      induction l with
      | nil => rfl
      | cons i l hl => simp only [applyCuts,List.foldr_cons] at hl ⊢; rw [hl,step]
    rw [mesh,mesh,mesh,ih,eq]

def Boundary (c : Cell m) := Wall (fun _ => True) c
theorem small {r : ℝ} (hr : 0 ≤ r) (f : Form m) (n : ℕ) (w : Test m)
    (h : ∀ c, Inside c → Boundary c → (∀ i, width (c i) ≤ r * (1/3)^n) → f c w = 0)
    (c : Cell m) (hc : Inside c) (hb : Boundary c) (hw : ∀ i, width (c i) ≤ r) :
    mesh n f c w = 0 := by
  induction n generalizing r c with
  | zero => exact h _ hc hb (by simpa using hw)
  | succ n ih =>
    have step (l : List (Axis m)) (u : Cell m) (hu : Inside u) (hd : Boundary u)
        (v : ∀ i, width (u i) ≤ if i ∈ l then r else r/3) :
        applyCuts l (mesh n f) u w = 0 := by
      induction l generalizing u with
      | nil =>
        exact ih (r:=r/3) (by positivity) (by
          rw [show r/3 * (1/3)^n = r * (1/3)^(n+1) by ring]; exact h)
          u hu hd (by simpa using v)
      | cons i l hl =>
        have e (b : Seg → Seg) (h₀ : Third b) : applyCuts l (mesh n f) (tr i b u) w = 0 := by
          apply hl _ (hu.cut (.inr h₀) i) (Wall.cut hd hu (.inr h₀) i)
          intro j
          by_cases hj : j = i
          · subst j
            have wi : width (u i) ≤ r := by simpa using v i
            rw [tr_self]
            have he : width (b (u i)) = width (u i)/3 := by
              rcases h₀ with rfl|rfl|rfl <;> simp only [width,left,inner,right] <;> ring
            rw [he]
            split <;> linarith
          · rw [tr_other hj]; simpa [hj] using v j
        change cut3 i (applyCuts l (mesh n f)) u w = 0
        rw [cut3]
        split
        · next he =>
            apply hl u hu hd
            intro j
            by_cases hj : j = i
            · subst j
              simp only [width,he,sub_self]
              split <;> linarith
            · simpa [hj] using v j
        simp only [AddMonoidHom.add_apply,e left (.inl rfl),e inner (.inr (.inl rfl)),
          e right (.inr (.inr rfl)),add_zero]
    exact step _ c hc hb (by simpa using hw)
end
end MF31.Cube.Ternary

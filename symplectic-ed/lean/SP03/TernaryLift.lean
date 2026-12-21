module
public import SP03.TernaryBase

/-! From the selected entries to the whole symmetric tensor.
A zero test on the free coordinates propagates through all slices. -/
@[expose] public section
noncomputable section
namespace SP03.Projective.Ternary
open Matrix
set_option synthInstance.maxSize 512
variable {τ ρ : Type}

def Along (v : H × τ → F) : Prop :=
  ∀ j, Null red O (fun i => v (i,j)) ∧ v (none,j) = v (last,j)

theorem along2 {v : W2 → F} (h : Null red C2 v) : Along v := by
  obtain ⟨_,s,a⟩ := parts h
  intro j
  have e : (fun i => v (i,j)) = fun i => v (j,i) := funext fun i => s i j
  exact ⟨e.symm ▸ (a j).1,(null_cut h).2 j⟩

variable [Fintype τ] [DecidableEq τ] {A : Matrix ρ (H × τ) (ZData 2)}
theorem along_next (p : ∀ {v}, Null red (cut A none last) v → Along v)
    {w : H × H × τ → F} (h : Null red (cut (grow A) none last) w) : Along w := by
  rintro ⟨i,j⟩
  have e : (fun a => w (a,i,j)) = fun a => w (i,a,j) :=
    funext fun a => (null_grow (null_cut h).1).2 a i j
  exact ⟨e.symm ▸ (p (null_child h i) j).1,(null_cut h).2 (i,j)⟩

def letters : List H := [c7,c8,c9,c11,c12,c13,c14,c15]

theorem small {v : H → F} (h : Null red O v) (s : v none = v last)
    (z : ∀ i ∈ letters, v i = 0) : v = 0 := by
  apply linearZero v h (s.trans (z c15 (by simp [letters]))) <;> apply z <;> simp [letters]

omit [Fintype τ] [DecidableEq τ] in
theorem by_slices {v : H × τ → F} (a : Along v)
    (h : ∀ i ∈ letters, (fun j => v (i,j)) = 0) : v = 0 := by
  funext k
  exact congrFun (small (a k.2).1 (a k.2).2 fun i hi => congrFun (h i hi) k.2) k.1

theorem detect2 {l : List W2}
    (p : ∀ {v}, Null red C2 v → (∀ j ∈ l, v j = 0) →
      ∀ i ∈ letters, ∀ j ∈ letters, v (i,j) = 0) :
    Detected red C2 l := by
  intro v h z
  exact by_slices (along2 h) fun i hi =>
    small ((parts h).2.2 i).1 ((parts h).2.2 i).2 (p h z i hi)

theorem detect_next {l : List (H × τ)} {t : List (H × H × τ)}
    (a : ∀ {v}, Null red (cut A none last) v → Along v)
    (d : Detected red (cut A none last) l)
    (p : ∀ {v}, Null red (cut (grow A) none last) v → (∀ j ∈ t, v j = 0) →
      ∀ i ∈ letters, ∀ j ∈ l, v (i,j) = 0) :
    Detected red (cut (grow A) none last) t := by
  intro v h z
  exact by_slices (along_next a h) fun i hi => d _ (null_child h i) (p h z i hi)

end SP03.Projective.Ternary
end

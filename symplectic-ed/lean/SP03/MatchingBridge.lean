module
public import SP03.MatchingCount

/-! Keep track of solutions whose matched coordinates lie on opposite sides of a fixed cut. -/
@[expose] public section
noncomputable section
namespace SP03.Matching
open Matrix
variable {m n : ℕ}

variable {k r t : ℕ}
def across (k : ℕ) (X : ComplexMat m) :=
  ∃ i j : Fin m, i.val < k ∧ k ≤ j.val ∧ hit X i j

def tag (p : ℕ) (X : ComplexMat m) :=
  ∀ i j : Fin m, i.val = 0 → j.val ≠ 0 → (hit X i j ↔ j.val=p)

def offered (k m t : ℕ) (P : ComplexMat m → Prop) :=
  ∀ d : Idx m → ℂ, AlgebraicIndependent ℚ d →
    ∃ X : Fin t → ComplexMat m, Function.Injective X ∧
      ∀ i, Good d (X i) ∧ across k (X i) ∧ P (X i)

def bridges (k m t : ℕ) := offered k m t (fun _ => True)

theorem tag_unique {i j : ℕ} {X : ComplexMat m}
    (hi : i<m) (hj : j<m) (u : tag i X) (v : tag j X) : i=j := by
  let l : Fin m := ⟨0,by omega⟩
  by_cases z : i=0
  · by_contra ne
    exact ne ((u l ⟨j,hj⟩ rfl (show j≠0 by omega)).mp
      ((v l ⟨j,hj⟩ rfl (show j≠0 by omega)).mpr rfl)).symm
  exact (v l ⟨i,hi⟩ rfl z).mp ((u l ⟨i,hi⟩ rfl z).mpr rfl)

theorem combine {u : ℕ} {P Q : ComplexMat m → Prop}
    (s : offered k m t P) (l : offered k m u Q) (h : ∀ X, P X → Q X → False) :
    offered k m (t+u) (fun X => P X ∨ Q X) := by
  intro d a
  obtain ⟨X,x,f⟩ := s d a
  obtain ⟨Y,y,g⟩ := l d a
  have e (i j) : X i ≠ Y j := by
    intro b
    exact h _ (b ▸ (f i).2.2) (g j).2.2
  let v : Fin t ⊕ Fin u ≃ Fin (t+u) := finSumFinEquiv
  refine ⟨Sum.elim X Y ∘ v.symm,(disjoint_sum x y e).comp v.symm.injective,fun i => ?_⟩
  unfold Function.comp
  rcases v.symm i with i|i
  · exact ⟨(f i).1,(f i).2.1,.inl (f i).2.2⟩
  · exact ⟨(g i).1,(g i).2.1,.inr (g i).2.2⟩

theorem forget {P : ComplexMat m → Prop} (s : offered k m t P) : bridges k m t := by
  intro d a
  obtain ⟨X,x,f⟩ := s d a
  exact ⟨X,x,fun i => ⟨(f i).1,(f i).2.1,trivial⟩⟩

theorem options (p : Fin r → ℕ) (inj : Function.Injective p) (b : ∀ i, p i<m)
    (s : ∀ i, offered k m t (tag (p i))) :
    offered k m (r*t) (fun X => ∃ i, tag (p i) X) := by
  intro d a
  choose X x f using fun i => s i d a
  let A (i : Fin r × Fin t) := X i.1 i.2
  have h : Function.Injective A := by
    rintro ⟨i,l⟩ ⟨j,v⟩ e
    change X i l=X j v at e
    have t := (f i l).2.2
    rw [e] at t
    obtain rfl := inj (tag_unique (b i) (b j) t (f j v).2.2)
    exact Prod.ext rfl (x _ e)
  let v := (finProdFinEquiv (m:=r) (n:=t)).symm
  exact ⟨A ∘ v,h.comp v.injective,fun i => ⟨(f _ _).1,(f _ _).2.1,(v i).1,(f _ _).2.2⟩⟩

theorem tag_pair {M : ComplexMat m} {f : Fin 2 → Fin m}
    (u : (f 0).val=0) (l : hit M (f 0) (f 1))
    (s : ∀ j, hit M (f 0) j → ∃ i, f i=j) : tag (f 1).val M := by
  intro i j z ne
  have e : i=f 0 := Fin.ext (z.trans u.symm)
  subst i
  constructor
  · intro h
    obtain ⟨b,rfl⟩ := s j h
    fin_cases b
    · exact (ne u).elim
    · rfl
  · intro t
    rwa [Fin.ext t]

theorem opposite_pair (u : 0<k) (i : Fin (m+2)) (e : k ≤ i.val) :
    offered k (m+2) (8*lower m) (tag i.val) := by
  intro d a
  let f : Fin 2 → Fin (m+2) := ![0,i]
  have w : Function.Injective f := by
    intro j l h
    have n : i ≠ 0 := by
      intro j
      rw [j,Fin.val_zero] at e
      omega
    fin_cases j <;> fin_cases l <;> first | rfl | simp [f,n,Ne.symm n] at h
  obtain ⟨X,x,g⟩ := position tiles_two (diagonal_points m) (by omega) f w a
  refine ⟨X,x,fun j => ?_⟩
  have l := (g j).2.2 0 1 (fun _ h => h)
  exact ⟨(g j).1,⟨0,i,u,e,l⟩,tag_pair (f:=f) rfl l ((g j).2.1 0)⟩

end SP03.Matching

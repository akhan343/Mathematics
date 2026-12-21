module
public import SP03.MatchingPair
public import SP03.MatchingSingle

/-! Symplectic coordinate relabelling and detection of a prescribed first block. -/
@[expose] public section
noncomputable section
namespace SP03.Matching
open Matrix
variable {m n : ℕ}

variable {k : ℕ}

def both (e : Fin m ≃ Fin n) := Equiv.sumCongr e e
def place (e : Fin m ≃ Fin n) := reindexRingEquiv ℂ (both e)

theorem place_apply (e : Fin m ≃ Fin n) (X : ComplexMat m) (i j : Idx m) :
    place e X (both e i) (both e j)=X i j := by
  change X ((both e).symm _) ((both e).symm _) = _
  simp

theorem place_std (e : Fin m ≃ Fin n) : place e (std m ℂ)=std n ℂ := by
  ext i j
  obtain ⟨i,rfl⟩ := (both e).surjective i
  obtain ⟨j,rfl⟩ := (both e).surjective j
  rw [place_apply]
  rcases i with i|i <;> rcases j with j|j <;> simp [both,std_blocks,Matrix.one_apply]

theorem place_good {e : Fin m ≃ Fin n} {d : Idx n → ℂ} {X : ComplexMat m}
    (g : Good (d ∘ both e) X) : Good d (place e X) := by
  have l : place e (diagonal (d ∘ both e)) = diagonal d := by
    ext i j
    obtain ⟨i,rfl⟩ := (both e).surjective i
    obtain ⟨j,rfl⟩ := (both e).surjective j
    simp [place_apply,diagonal_apply]
  have t (A : ComplexMat m) : place e Aᵀ=(place e A)ᵀ := rfl
  obtain ⟨sp,s⟩ := polynomial_system.mp g.1
  refine ⟨polynomial_system.mpr ⟨?_,?_⟩,?_⟩
  · simpa only [Sp,map_mul,t,place_std] using congrArg (place e) (show Xᵀ * std m ℂ * X = _ from sp)
  · unfold skew residual at s ⊢
    simpa only [t,map_mul,map_neg,map_sub,l,place_std] using congrArg (place e) s
  · rw [injective_iff_map_eq_zero]
    intro H h
    obtain ⟨B,rfl⟩ := (place e).surjective H
    have c : place e (linMat (diagonal (d ∘ both e)) X B)=0 := by
      simp only [linMat,altPart,symPart,normalPart,map_mul,map_add,map_sub,t,l,place_std]
      exact h
    have z : linOp (diagonal (d ∘ both e)) X B = 0 :=
      (place e).injective (c.trans (map_zero _).symm)
    rw [g.2 (z.trans (map_zero _).symm),map_zero]

def hit (X : ComplexMat k) (i j : Fin k) :=
  X (.inl i) (.inl j) ≠ 0 ∨ X (.inl i) (.inr j) ≠ 0

theorem place_hit (e : Fin m ≃ Fin n) (X : ComplexMat m) (i j : Fin m) :
    hit (place e X) (e i) (e j) ↔ hit X i j := by
  unfold hit
  change place e X (both e (.inl i)) (both e (.inl j)) ≠ 0 ∨
    place e X (both e (.inl i)) (both e (.inr j)) ≠ 0 ↔ _
  rw [place_apply,place_apply]

def slot (m n : ℕ) (i : Fin m) : Fin (m+n) := finSumFinEquiv (.inl i)

theorem inside (X : ComplexMat m) (Y : ComplexMat n) (i j : Fin m) :
    hit (block X Y) (slot m n i) (slot m n j) ↔ hit X i j := by
  unfold hit
  change block X Y (left m n (.inl i)) (left m n (.inl j)) ≠ 0 ∨
    block X Y (left m n (.inl i)) (left m n (.inr j)) ≠ 0 ↔ _
  simp [left,block_apply]

theorem only_inside (X : ComplexMat m) (Y : ComplexMat n) (i : Fin m) (j : Fin (m+n))
    (h : hit (block X Y) (slot m n i) j) : ∃ l, slot m n l=j := by
  obtain ⟨l,rfl⟩ := finSumFinEquiv.surjective j
  rcases l with l|l
  · exact ⟨l,rfl⟩
  · change block X Y (left m n (.inl i)) (right m n (.inl l)) ≠ 0 ∨
      block X Y (left m n (.inl i)) (right m n (.inr l)) ≠ 0 at h
    simp [left,right,block_apply] at h

def Supply (m t : ℕ) :=
  ∀ d : Idx m → ℂ, AlgebraicIndependent ℚ d →
    ∃ X : Fin t → ComplexMat m, Function.Injective X ∧ ∀ i, Good d (X i)

def Tiles (m t : ℕ) (P : ComplexMat m → Prop) :=
  ∀ d : Idx m → ℂ, AlgebraicIndependent ℚ d →
    ∃ X : Fin t → ComplexMat m, Function.Injective X ∧
      ∀ i, Good d (X i) ∧ Mobile (X i) ∧ P (X i)

theorem position {r t : ℕ} {P : ComplexMat m → Prop}
    (h : Tiles m r P) (s : Supply n t) (w : m+n=k) (f : Fin m → Fin k)
    (i : Function.Injective f) {d : Idx k → ℂ} (a : AlgebraicIndependent ℚ d) :
    ∃ Z : Fin (r*t) → ComplexMat k, Function.Injective Z ∧ ∀ l, Good d (Z l) ∧
      (∀ p j, hit (Z l) (f p) j → ∃ u, f u=j) ∧
      (∀ p q, (∀ A, P A → hit A p q) → hit (Z l) (f p) (f q)) := by
  obtain ⟨e,b⟩ := Series.extend_finite (slot m n) f
    (finSumFinEquiv.injective.comp Sum.inl_injective) i (finCongr w)
  have u := a.comp _ (both e).injective
  obtain ⟨X,x,z⟩ := h _ (u.comp (left m n) ((mergeIdx m n).injective.comp Sum.inl_injective))
  obtain ⟨Y,y,g⟩ := s _ (u.comp (right m n) ((mergeIdx m n).injective.comp Sum.inr_injective))
  let E := (finProdFinEquiv (m:=r) (n:=t)).symm
  refine ⟨fun l => place e (block (X (E l).1) (Y (E l).2)),?_,?_⟩
  · intro l j h
    obtain ⟨v,q⟩ := block_inj.mp ((place e).injective h)
    exact E.injective (Prod.ext (x v) (y q))
  · intro l
    let A := X (E l).1
    let B := Y (E l).2
    obtain ⟨c,o,p⟩ := z (E l).1
    refine ⟨place_good (join u c (g _) o),?_,?_⟩
    · intro i j l
      obtain ⟨j,rfl⟩ := e.surjective j
      rw [← b,place_hit] at l
      obtain ⟨v,rfl⟩ := only_inside A B i j l
      exact ⟨v,(b v).symm⟩
    · intro i j h
      rw [← b,← b,place_hit,inside]
      exact h _ p

end SP03.Matching

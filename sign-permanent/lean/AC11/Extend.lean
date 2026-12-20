module
public import AC11.Seed

/-! Attach a signed path to a matrix whose remaining columns have
a fixed-point-free involution. -/
@[expose] public section
namespace AC11.Seed
open Finset Equiv Path
noncomputable section
variable {m t : ℕ}

abbrev BigCol (t m : ℕ) := Col t ⊕ Fin m
abbrev BigRow (t m : ℕ) := Fin (m+1) ⊕ (Unit ⊕ (Fin (t+1) × Bool))
def rowIndex (t m : ℕ) : Fin (size t + m) ≃ BigRow t m :=
  (Fintype.equivFinOfCardEq (by simp [BigRow,size]; omega)).symm
def colIndex (t m : ℕ) : Fin (size t + m) ≃ BigCol t m :=
  (Fintype.equivFinOfCardEq (by simp [BigCol,Col,H,size]; omega)).symm

def big (A : Mat (m+1)) (u : Fin m → ℤ) : BigRow t m → BigCol t m → ℤ
  | .inl i, .inl _ => A i 0
  | .inl i, .inr j => A i j.succ
  | .inr (.inl _), .inl j => guardRow j
  | .inr (.inl _), .inr j => u j
  | .inr (.inr i), .inl j => entry (.inr i) j
  | .inr (.inr _), .inr _ => 1

def attach (t : ℕ) (A : Mat (m+1)) (u : Fin m → ℤ) :=
  relabel (rowIndex t m) (colIndex t m) (big A u)

theorem attach_sign (ht : 0 < t) {A : Mat (m+1)} (ha : Sign A)
    {u : Fin m → ℤ} (hu : ∀ j, u j = 1 ∨ u j = -1) : Sign (attach t A u) := by
  have eh (i : Row t) (j : Col t) : entry i j = 1 ∨ entry i j = -1 := by
    have h := signed ht ((rows t).symm i) ((cols t).symm j)
    simpa [matrix,relabel] using h
  have h (i : BigRow t m) (j : BigCol t m) : big A u i j = 1 ∨ big A u i j = -1 := by
    rcases i with i|(_|i) <;> rcases j with j|j
    · exact ha i 0
    · exact ha i j.succ
    · exact eh (.inl true) j
    · exact hu j
    · exact eh (.inr i) j
    · exact Or.inl rfl
  exact fun i j => h _ _

def extra (y : Tail m) := ∑ j, bitSign (y j)
def out (u : Fin m → ℤ) (y : Tail m) := ∑ j, u j * bitSign (y j)
def edge (z : ℤ) (x : State t) (i : Fin (t+1)) :=
  (base x i + z)^2 - (node x i + node x (i.val+1))^2
def score (A : Mat (m+1)) (y : Tail m) (x : State t) (z : ℤ) :=
  W x * z * combined A y x * ∏ i, edge (extra y) x i

theorem big_sum (t : ℕ) (A : Mat (m+1)) (u : Fin m → ℤ) :
    (∑ y : Tail m, polar y * ∑ x : State t,
      score A y x (-E x.1 + rest x + out u y)) =
    2^(size t+m) * per (attach t A u) := by
  rw [attach,← glynn_relabel]
  symm
  rw [show (∑ y : Tail m, polar y * ∑ x : State t, score A y x (-E x.1 + rest x + out u y)) =
    ∑ p : State t × Tail m, polar p.2 * score A p.2 p.1 (-E p.1.1 + rest p.1 + out u p.2)
    by simp only [Fintype.sum_prod_type (α₁ := State t) (α₂ := Tail m),mul_sum]; rw [sum_comm]]
  let e := (sumArrowEquivProdArrow (Col t) (Fin m) Bool).trans
    (Equiv.prodCongr (unpack t) (Equiv.refl _))
  apply Fintype.sum_equiv e
  intro w
  let x := unpack t (fun j => w (.inl j))
  let y : Tail m := fun j => w (.inr j)
  have hw : polar w = W x * polar y := by
    simp only [x,y,W,polar,Fintype.prod_sum_type,Fintype.prod_prod_type,Fintype.prod_bool]
    rfl
  let L (i : BigRow t m) := ∑ j, big A u i j * bitSign (w j)
  have hs (i) : L i = dot x (fun j => big A u i (.inl j)) +
      ∑ j, big A u i (.inr j) * bitSign (y j) := by
    simp only [L,Fintype.sum_sum_type,dot,x,Equiv.symm_apply_apply]
    rfl
  have hg : L (.inr (.inl ())) = -E x.1 + rest x + out u y := by
    rw [hs]; simp only [big,dot_guard,out]
  have hf : (∏ i, L (.inl i)) = combined A y x := by
    simp only [combined,fill,hs,big]
    apply prod_congr rfl
    intro i _
    rw [← dot_total]
    simp only [dot,one_mul,mul_sum]
  have he (i : Fin (t+1)) :
      (∏ b, L (.inr (.inr (i,b)))) = edge (extra y) x i := by
    simp only [Fintype.prod_bool,hs,big,dot_edge,one_mul,edge,extra,
      show bitSign true = 1 by decide,show bitSign false = -1 by decide]
    ring
  change polar w * (∏ i, L i) = polar y * score A y x (-E x.1 + rest x + out u y)
  rw [hw,Fintype.prod_sum_type,hf,Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp only [he,hg,score]
  simp
  ring

theorem outside (t : ℕ) (A : Mat (m+1)) (u : Fin m → ℤ) (τ : Perm (Fin m))
    (hp : ∀ i j, A i (τ j).succ = A i j.succ) (hu : ∀ j, u (τ j) = -u j) :
    (∑ y : Tail m, polar y * ∑ x : State t, score A y x (-E x.1 + rest x)) =
    2^(size t+m) * per (attach t A u) := by
  rw [← big_sum]
  let e := τ.arrowCongr (Equiv.refl Bool)
  have h (y : Tail m) (x : State t) :
      polar y * score A y x (-E x.1 + rest x + out u y) +
      polar (e y) * score A (e y) x (-E x.1 + rest x + out u (e y)) =
      2*(polar y * score A y x (-E x.1 + rest x)) := by
    have hy (j) : e y (τ j) = y j := by simp [e]
    have hw : polar (e y) = polar y := by
      rw [polar,← Equiv.prod_comp τ]; simp only [hy,polar]
    have hd : extra (e y) = extra y := by
      rw [extra,← Equiv.sum_comp τ]; simp only [hy,extra]
    have hz : out u (e y) = -out u y := by
      rw [out,← Equiv.sum_comp τ]; simp only [hy,hu,neg_mul,sum_neg_distrib,out]
    have hc : combined A (e y) x = combined A y x := by
      unfold combined fill
      apply prod_congr rfl
      intro i _
      rw [← Equiv.sum_comp τ]; simp only [hy,hp]
    simp only [score,hw,hd,hz,hc]
    ring
  let f (y : Tail m) := polar y * ∑ x : State t, score A y x (-E x.1 + rest x + out u y)
  have he : (∑ y, f y) + (∑ y, f (e y)) =
      2*(∑ y : Tail m, polar y * ∑ x : State t, score A y x (-E x.1 + rest x)) := by
    simp only [f,mul_sum,← sum_add_distrib,h]
  rw [Equiv.sum_comp e f,← two_mul] at he
  unfold f at he
  exact (mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) he).symm

end
end AC11.Seed

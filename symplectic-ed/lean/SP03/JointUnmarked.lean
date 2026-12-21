module
public import SP03.JointBridgeEscape

/-! A symmetric point at infinity when the derivative conditions on the diagonal are omitted. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JointBridge.Unmarked
open Matrix PrimeLift Gauge.Plane.Pole Gauge.Plane.Pole.Cut
variable {R : Type} [Field R] {m : ℕ} {i j : Fin m} {e : R}

def v (i j : Fin m) (e : R) (k : Fin m) := if k=i then 1 else if k=j then e else 0
def c (i j : Fin m) (e : R) (s : R) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun x y => s * v i j e x * v i j e y
def direction (i j : Fin m) (e : R) (a b : Fin m → R) : Mat m R :=
  fromBlocks (c i j e (b i-b j)) 0 0 (c i j e (a j-a i))

theorem symm (i j : Fin m) (e s : R) : (c i j e s)ᵀ=c i j e s := by
  ext x y; simp only [c,transpose_apply,of_apply]; ring
theorem vanish (n : i≠j) (p : e * e = -1) (s t : R) :
    c i j e s * c i j e t=0 := by
  ext x y
  rw [Matrix.mul_apply,Matrix.zero_apply,
    ← Finset.sum_subset (s₁:={i,j}) (Finset.subset_univ _) (by
      intro a _ ha
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ha
      simp [c,v,ha.1,ha.2])]
  rw [Finset.sum_pair n]
  simp only [c,of_apply,show v i j e i=1 by simp [v],show v i j e j=e by simp [v,n.symm]]
  linear_combination s * t * v i j e x * v i j e y * p

theorem sym_dir (i j : Fin m) (e : R) (a b : Fin m → R) :
    (direction i j e a b)ᵀ=direction i j e a b := by
  simp [direction,fromBlocks_transpose,symm]

theorem quad_dir (n : i≠j) (p : e * e = -1) (a b : Fin m → R) :
    quadratic (direction i j e a b)=0 := by
  unfold quadratic
  rw [sym_dir]
  change direction i j e a b * std m R * direction i j e a b - _ = 0
  simp [direction,std_blocks,fromBlocks_multiply,vanish n p,fromBlocks_zero]

theorem balance (i j : Fin m) (e : R) (a b : Fin m → R) :
    diagonal a * c i j e (b i-b j) - c i j e (b i-b j) * diagonal a =
    -(diagonal b * c i j e (a j-a i) - c i j e (a j-a i) * diagonal b) := by
  ext x y
  simp only [Matrix.sub_apply,diagonal_mul,mul_diagonal,Matrix.neg_apply,c,of_apply,v]
  split_ifs <;> subst_vars <;> ring

theorem linear_dir (i j : Fin m) (e : R) (a b : Fin m → R) :
    Cut.linear (diagonal (Sum.elim a b)) (direction i j e a b)=0 := by
  have q : diagonal (Sum.elim a b) = fromBlocks (diagonal a) 0 0 (diagonal b) := by
    rw [fromBlocks_diagonal]
  unfold Cut.linear
  rw [diagonal_transpose,sym_dir]
  let T := diagonal (Sum.elim a b) * direction i j e a b -
    direction i j e a b * diagonal (Sum.elim a b)
  have h : Tᵀ= -T := by
    unfold T
    rw [transpose_sub,transpose_mul,transpose_mul,diagonal_transpose,sym_dir,neg_sub]
  change T * std m R - std m R * Tᵀ = 0
  rw [h,Matrix.mul_neg,sub_neg_eq_add]
  let B := diagonal b * c i j e (a j-a i) - c i j e (a j-a i) * diagonal b
  have l : T=fromBlocks (-B) 0 0 B := by
    have y := balance i j e a b
    unfold B
    rw [← y]
    simp only [T,q,direction,fromBlocks_multiply,sub_eq_add_neg,fromBlocks_neg,
      fromBlocks_add,mul_zero,zero_mul,add_zero,zero_add,neg_zero]
  rw [l]
  simp [std_blocks,fromBlocks_multiply,fromBlocks_add,fromBlocks_zero]

theorem obstruction (n : i≠j) (p : e * e = -1) (a b : Fin m → R) (k : b i≠b j) :
    ∃ W : Mat m R, Wᵀ=W ∧ Cone ∅ (diagonal (Sum.elim a b)) W ∧ W (.inl i) (.inl i)≠0 := by
  refine ⟨_,sym_dir i j e a b,⟨quad_dir n p a b,by rw [sym_dir,quad_dir n p],
    linear_dir _ _ _ _ _,by rw [diagonal_transpose,sym_dir,linear_dir],by simp⟩,?_⟩
  simpa [direction,c,v] using sub_ne_zero.mpr k

theorem at_prime :
    ∃ W : Mat 4 (ZMod 1009), Wᵀ=W ∧ Cone ∅ (liftZ witness (ZMod 1009)) W ∧
      W (.inl 0) (.inl 0)≠0 := by
  let : Fact (Nat.Prime 1009) := ⟨by norm_num⟩
  let a : Fin 4 → ZMod 1009 := ![1,5,12,70]
  let b : Fin 4 → ZMod 1009 := ![23,68,83,37]
  have eq : liftZ witness (ZMod 1009)=diagonal (Sum.elim a b) := by
    unfold liftZ witness
    rw [RingHom.mapMatrix_apply,diagonal_map (map_zero _)]
    congr 1
    funext i
    cases i with | inl j | inr j => fin_cases j <;> rfl
  rw [eq]
  exact obstruction (i:=0) (j:=1) (by decide) (e:=(469 : ZMod 1009))
    (by decide +kernel) a b (by decide +kernel)

end SP03.Series.JointBridge.Unmarked
end

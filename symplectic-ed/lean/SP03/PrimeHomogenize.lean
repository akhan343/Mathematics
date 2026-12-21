module
public import SP03.PrimeSpread

/-! Homogenizing a coordinate eliminant supplies one equation cutting
out the corresponding coordinate hyperplane at infinity. -/
@[expose] public section
noncomputable section
namespace SP03.PrimeFiber
open Matrix PrimeLift MvPolynomial
variable {m : ℕ} {K : Type} [Field K]


variable {R : Type} [CommRing R] {i : Entry m} {n : ℕ} {d : Base m} {a : Fin n → Base m}

def embed (m : ℕ) : Base m →+* Relation m :=
  eval₂Hom (Int.castRingHom (Relation m)) (fun i => X (.inl i))

def lifted (i : Entry m) (d : Base m) (a : Fin n → Base m) : Relation m :=
  let Y : Relation m := X (.inr (some i))
  let T : Relation m := X (.inr none)
  embed m d * Y ^ n + ∑ j, embed m (a j) * Y ^ j.val * T ^ (n-j.val)

theorem coefficient_test (f : Base m →+* R) (t : R) (Z : Mat m R) (q : Base m) :
    test (embed m q) (f.mapMatrix (universal m)) t Z = f q := by
  unfold test
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [show (C c : Base m) = (c:Base m) by simp,map_intCast,map_intCast]
    exact map_intCast (eval₂Hom (Int.castRingHom R) (point (f.mapMatrix (universal m)) t Z)) c
  | add a b ha hb => rw [map_add,eval₂_add,ha,hb,map_add]
  | mul_X a j h => rw [map_mul,eval₂_mul,h,map_mul,embed,eval₂Hom_X',eval₂_X]; rfl

theorem evaluate (i : Entry m) (d : Base m) (a : Fin n → Base m)
    (f : Base m →+* R) (t : R) (Z : Mat m R) :
    test (lifted i d a) (f.mapMatrix (universal m)) t Z =
      f d * entries Z i ^ n + ∑ j, f (a j) * entries Z i ^ j.val * t ^ (n-j.val) := by
  have c := coefficient_test f t Z
  unfold test at c ⊢
  simp only [lifted,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_sum,c]
  rfl

theorem at_zero (i : Entry m) (d : Base m) (a : Fin n → Base m) (φ : Base m →+* K) :
    initial (φ.mapMatrix (universal m)) (lifted i d a) = C (φ d) * X i ^ n := by
  change test _ ((C.comp φ).mapMatrix (universal m)) 0 (generic m K) = _
  rw [evaluate,Finset.sum_eq_zero,add_zero]
  · rfl
  · intro j _
    rw [zero_pow (Nat.sub_ne_zero_of_lt j.isLt),mul_zero]

end SP03.PrimeFiber

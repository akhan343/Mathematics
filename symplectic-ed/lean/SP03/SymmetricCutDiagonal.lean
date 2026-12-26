module
public import SP03.SymmetricCutDrop

/-! The diagonal divided differences have top coefficient one in each separate variable. -/
@[expose] public section
noncomputable section
namespace SP03.QuadSpan
open Matrix MvPolynomial
set_option maxHeartbeats 1200000
variable {ι R : Type} [CommRing R]
open scoped Polynomial
variable [DecidableEq ι]

def divided (p : Polynomial R) (a : R) := p /ₘ (Polynomial.X - Polynomial.C a)

theorem divided_eq {p : Polynomial R} {a : R} (z : p.eval a = 0) :
    (Polynomial.X - Polynomial.C a) * divided p a = p := by
  have e := Polynomial.modByMonic_add_div p (Polynomial.X - Polynomial.C a)
  rwa [Polynomial.modByMonic_X_sub_C_eq_C_eval,z,map_zero,zero_add] at e

theorem take_divided [Nontrivial R] {p : Polynomial R} {a : R} (z : p.eval a = 0)
    (b : p.Monic) (m : 0 < p.natDegree) (i : ι) :
    take i p (along i (divided p a)) = 1 := by
  have t := (Polynomial.monic_X_sub_C a).of_mul_monic_left
    (show ((Polynomial.X - Polynomial.C a) * divided p a).Monic by rw [divided_eq z]; exact b)
  have n : (divided p a).natDegree = p.natDegree-1 := by
    rw [divided,Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C a),
      Polynomial.natDegree_X_sub_C]
  rw [take,lift_along,← Polynomial.map_modByMonic _ b,
    (Polynomial.modByMonic_eq_self_iff b).mpr (Polynomial.degree_lt_degree (by omega)),
    Polynomial.coeff_map,← n,t.coeff_natDegree,map_one]

theorem divided_system [Fintype ι] {p : ι → Polynomial R} {y : ι → R}
    (z : ∀ i, (p i).eval (y i)=0) :
    diagonal (separated fun i => divided (p i) (y i)) *ᵥ delta y = separated p := by
  funext i
  rw [mulVec_diagonal]
  have t := congrArg (along i) (divided_eq (z i))
  rw [map_mul,map_sub,along,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,Polynomial.eval₂_C] at t
  exact (mul_comm _ _).trans t

theorem remove [Fintype ι] [Nontrivial R] {p : ι → Polynomial R} {y : ι → R}
    (z : ∀ i, (p i).eval (y i)=0) (b : ∀ i, (p i).Monic) (m : ∀ i, 0 < (p i).natDegree)
    (L : Set (S ι R)) (closed : ∀ i, ∀ f ∈ L, take i (p i) f ∈ L)
    (w : R) (s : Finset ι) {u : S ι R} (l : u ∈ L)
    (e : u - C w * ∏ j ∈ s, separated (fun i => divided (p i) (y i)) j ∈ J (separated p)) :
    ∃ f ∈ L, f - C w ∈ J (separated p) := by
  induction s using Finset.induction_on generalizing u with
  | empty => exact ⟨u,l,by simpa using e⟩
  | @insert i s g ih =>
    let r := fun j => divided (p j) (y j)
    let f := C w * ∏ j ∈ s, separated r j
    have a : liftVar i f=Polynomial.C f := by
      rw [show f=C w * ∏ j ∈ s, separated r j from rfl,map_mul,liftC,map_prod,map_mul,map_prod]
      exact congrArg (fun t => Polynomial.C (C w)*t) (Finset.prod_congr rfl
        fun j hj => lift_other _ i j (fun k => g (k ▸ hj)))
    have k : u+(-f) * along i (r i) ∈ J (separated p) := by
      rw [Finset.prod_insert g,mul_left_comm,← mul_assoc] at e
      rw [neg_mul,← sub_eq_add_neg]
      convert e using 2
      unfold f separated r
      ring
    have t := take_ideal b i k
    rw [take_add,take_mul _ (show liftVar i (-f)=Polynomial.C (-f) by rw [map_neg,a,map_neg]),
      take_divided (z i) (b i) (m i),mul_one,← sub_eq_add_neg] at t
    exact ih (closed i u l) t

end SP03.QuadSpan
end

module
public import SP03.TriangleLinear

/-! Independence of any three coupling columns on the chosen diagonal. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift


variable {s : Place}
theorem At.pm (s : Place) (a : B) : At s (pm ℂ a) (pm K a) := by
  unfold Triangle.pm; split; exact At.one s; exact (At.one s).neg
theorem atD (s : Place) (i : I) : At s (s.d i) (sample i) := s.lifts i
theorem atC (s : Place) (e a u) :
    At s (coeff s.d e a u) (coeff sample e a u) := by
  unfold coeff
  split
  · exact (At.pm s _).mul ((atD s _).sub ((At.pm s _).mul (atD s _)))
  · exact ((At.pm s _).mul (atD s _)).sub (atD s _)
theorem atO (s : Place) (e s' t b τ z) :
    At s (other s.d e s' t b τ z) (other sample e s' t b τ z) :=
  (((At.pm s _).mul (atC s _ _ _)).mul (atC s _ _ _)).mul (At.pm s _)
theorem atCoupling (s : Place) (e a) :
    Match s (coupling s.d e a) (coupling sample e a) := by
  intro i j
  simp only [coupling,of_apply]
  split
  · exact atO s _ _ _ _ _ _
  split
  · exact atO s _ _ _ _ _ _
  · exact (atO s _ _ _ _ _ _).sub ((At.pm s _).mul (atO s _ _ _ _ _ _))

def rest (a : C) : E → C := ![a+(0,1),a+(1,0),a+(1,1)]
def sub {R : Type} (M : Matrix E C R) (a : C) := M.submatrix id (rest a)
def minor {R : Type} [Field R] (M : Matrix E E R) :=
  M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
  M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0

set_option maxHeartbeats 4000000 in
theorem check : ∀ e a b, minor (sub (coupling sample e a) b) ≠ 0 := by decide +kernel

theorem triple (s : Place) (e a b) : (sub (coupling s.d e a) b).det ≠ 0 := by
  have t : Match s (sub (coupling s.d e a) b) (sub (coupling sample e a) b) :=
    fun i j => atCoupling s e a i (rest b j)
  apply t.det.ne
  rw [show (sub (coupling sample e a) b).det = minor (sub (coupling sample e a) b) by
    rw [Matrix.det_fin_three,minor]]
  exact check _ _ _

theorem missing (s : Place) {e : E} {a : C} {v : C → ℂ}
    (z : coupling s.d e a *ᵥ v=0) (b : C) (n : v b=0) : v=0 := by
  let M := coupling s.d e a
  have f : sub M b *ᵥ (v ∘ rest b) = 0 := by
    funext i
    have q := congrFun z i
    change (M *ᵥ v) i = 0 at q
    rcases cols b with rfl|rfl|rfl|rfl <;>
      simp only [Matrix.mulVec,dotProduct,sub,Matrix.submatrix_apply,id_eq,Function.comp_apply,
        Fin.sum_univ_three,sum_col,rest,cons_val_one,show ∀ a b c : C, ![a,b,c] 2=c by intros; rfl,cons_val_zero,
        show ∀ a b c d : B, ((a,b)+(c,d):C)=(a+c,b+d) by intros; rfl,bb,zero_add,add_zero,
        n,mul_zero,Pi.zero_apply] at q ⊢ <;> linear_combination q
  have k : v ∘ rest b=0 := by
    have p := congrArg (fun x => (sub M b)⁻¹ *ᵥ x) f
    simpa only [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (triple s e a b)),
      one_mulVec,mulVec_zero,M] using p
  funext i
  have m : ∀ b i, i=b ∨ ∃ j, rest b j=i := by decide
  rcases m b i with rfl|⟨j,rfl⟩
  · exact n
  · exact congrFun k j

end SP03.Triple.Triangle

module
public import SP03.EscapeCeilCheck

/-! An exact finite polynomial model for each prescribed pole order
and ramification bound on the base conic. -/
@[expose] public section
noncomputable section
namespace SP03.Series.EscapeCeil.Grid
open Matrix Gauge.Plane.Pole DiagPhase DiagPhase.FlowPole
open SP03.Series.Jet SP03.Series.Jet.FiniteCore
set_option maxHeartbeats 1300000
variable {s k L N : ℕ} {d : I → ℂ} {V : M} {X : HF} {A : Fin L → M}

/-- The recorded prefix has N coefficients, and the equations see L
coefficients, starting at the pole. -/
structure Size (s k N L : ℕ) : Prop where
  period : 0 < s
  depth : 0 < k
  width : s + 3*k ≤ 2*N
  length : s + 3*k + N ≤ L

theorem Size.positive (z : Size s k N L) : 0 < L := by
  obtain ⟨_,_,_,_⟩ := z
  omega

def Good (d : I → ℂ) (V : M) (s k : ℕ) (X : HF) :=
  critical (ray d V) X ∧ low (pole s k) X ∧ part (pole s k) X ≠ 0 ∧
  Shape d base (part (pole s k) X) ∧ lattice s X

/-- A prefix is feasible when its tail extends through the finite quadratic
test. The witnesses for that extension are not themselves counted. -/
def Feasible (d : I → ℂ) (V : M) (s k L : ℕ) (B : Fin N → M) :=
  ∃ A : Fin L → M, Equations s k d V A ∧
    (∀ i : Fin L, i.val = 0 → A i ≠ 0 ∧ Shape d base (A i)) ∧
    ∀ (i : Fin N) (j : Fin L), i.val = j.val → B i = A j

theorem from_test (a : AlgebraicIndependent ℚ (Sum.elim d (flat V)))
    (z : Size s k N L) (e : Equations s k d V A)
    (w : ∀ i : Fin L, i.val = 0 → A i ≠ 0 ∧ Shape d base (A i)) :
    ∃ X, Good d V s k X ∧ low (point s k N) (X - polynomial s k A) := by
  have l := z.positive
  obtain ⟨h,g,m,t⟩ := z
  have f : 0 < (N:ℚ)*step s := mul_pos (by exact_mod_cast (show 0<N by omega)) (pos h)
  have b : 1 - pole s k + (N:ℚ)*step s ≤ point s (2*k) L := by
    have v : (s:ℚ)+3*k+N ≤ L := by exact_mod_cast t
    have u := mul_le_mul_of_nonneg_right v (pos h).le
    unfold point exponent pole
    push_cast
    linarith [step_one h]
  have y := poly_low h k A
  have u := ((check_iff h (by omega : s+k<L)).mp e).mono b
  obtain ⟨X,c,x⟩ := lift_right a f zero_le_one (pole_neg h g).le y u
  have v := Jet.agree f y x
  have r : point s k N = pole s k + (N:ℚ)*step s := by
    unfold point pole exponent
    ring
  rw [← r] at x
  have j : part (pole s k) X = A ⟨0,l⟩ := by
    rw [v.2]
    simpa [point,exponent,pole] using at_point h k A ⟨0,l⟩
  have o := w ⟨0,l⟩ rfl
  rw [← j] at o
  refine ⟨X,⟨c,v.1,o.1,o.2,?_⟩,x⟩
  exact no_late_ramification a c (pole_neg h g) v.1 o.2
    (x.mono (cutoff h m)) (poly_fixed h _ _)

theorem feasible_iff (a : AlgebraicIndependent ℚ (Sum.elim d (flat V)))
    (z : Size s k N L) (B : Fin N → M) :
    Feasible d V s k L B ↔ ∃ X, Good d V s k X ∧ sample s k N X = B := by
  have l := z.length
  have h := z.period
  have g := z.depth
  constructor
  · rintro ⟨A,e,w,p⟩
    obtain ⟨X,c,k'⟩ := from_test a z e w
    refine ⟨X,c,?_⟩
    funext i
    let j : Fin L := ⟨i.val,by omega⟩
    have m : point s k i.val < point s k N := by
      rw [point,point,exponent,exponent,mul_lt_mul_iff_left₀ (pos h),
        sub_lt_sub_iff_right,Nat.cast_lt]
      exact i.isLt
    have v := low_iff.mp k' _ m
    rw [part_sub,sub_eq_zero] at v
    exact v.trans ((at_point h k A j).trans (p i j rfl).symm)
  rintro ⟨X,⟨c,x,n,w,f⟩,rfl⟩
  refine ⟨sample s k L X,necessity h (by omega) x f c,?_,?_⟩
  · intro i v
    rwa [sample,v,point,exponent,Nat.cast_zero,zero_sub,
      show -(k:ℚ)*step s = pole s k from rfl,and_iff_right n]
  intro i j e
  rw [sample,sample,e]

/-- Equality of cardinalities, including both existence and uniqueness of
the entire Hahn series for each feasible prefix. -/
theorem exact_count (a : AlgebraicIndependent ℚ (Sum.elim d (flat V))) (z : Size s k N L) :
    Nat.card {X // Good d V s k X} =
      Nat.card {B : Fin N → M // Feasible d V s k L B} := by
  let u : {X // Good d V s k X} → {B : Fin N → M // Feasible d V s k L B} :=
    fun x => ⟨sample s k N x.val,(feasible_iff a z _).mpr ⟨x.val,x.property,rfl⟩⟩
  apply Nat.card_congr (Equiv.ofBijective u ?_)
  constructor
  · rintro ⟨X,c,x,_,w,f⟩ ⟨Y,b,y,_,_,j⟩ p
    exact Subtype.ext (prefix_injective a z.period z.depth z.width c b x y w f j
      (congrArg Subtype.val p))
  rintro ⟨B,b⟩
  obtain ⟨X,c,rfl⟩ := (feasible_iff a z _).mp b
  exact ⟨⟨X,c⟩,rfl⟩

theorem sizes : Size 1 1 2 6 ∧ Size 3 1 3 9 ∧ Size 2 1 3 8 ∧ Size 4 3 7 20 :=
  ⟨⟨by decide,by decide,by decide,by decide⟩,⟨by decide,by decide,by decide,by decide⟩,
   ⟨by decide,by decide,by decide,by decide⟩,⟨by decide,by decide,by decide,by decide⟩⟩

#print axioms from_test
#print axioms feasible_iff
#print axioms exact_count
#print axioms sizes

end SP03.Series.EscapeCeil.Grid
end

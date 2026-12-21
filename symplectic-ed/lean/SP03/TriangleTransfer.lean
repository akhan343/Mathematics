module
public import SP03.TriangleChart

/-! Specialization of the linear systems and residual conics. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift


variable {T : Type} {s : Place} {f : Data ℂ} {g : Data K} {u : ℂ} {v : K}
    {y : Z T → ℂ} {x : Z T → K}

theorem atFront {y : D} {x : I → K} (h : ∀ i, At s (y i) (x i)) (e i j b t) :
    At s (front s.d y e i j b t) (front sample x e i j b t) :=
  (((At.pm s _).mul (h _)).mul (atC s _ _ _)).add
    ((((At.pm s _).mul (atC s _ _ _)).mul (At.pm s _)).mul (h _))

theorem atLin {y : D} {x : I → K} (h : ∀ i, At s (y i) (x i)) (z : At s u v) (e a q) :
    At s (lin s.d y u e a q) (lin sample x v e a q) := by
  unfold lin
  split
  · exact atFront h _ _ _ _ _
  split
  · exact atFront h _ _ _ _ _
  · exact ((At.pm s _).mul ((((atD s _).mul z).mul (atC s _ _ _)).sub (atFront h _ _ _ _ _))).sub
      (((((atD s _).mul z).mul (atC s _ _ _)).mul (At.pm s _)).sub (atFront h _ _ _ _ _))

theorem Fits.line (b : Fits s f g) (H : Chart T) (m : Line)
    (h : ∀ i, At s (y i) (x i)) (z : At s u v) :
    At s (line H f m y u) (line H g m x v) := by
  simp only [Triangle.line,b.left,b.right]
  refine ((b.factor _ _).mul (atLin (fun i => h (.inl i)) z _ _ _)).add (At.sum fun i => ?_)
  split
  · exact (atCoupling s _ _ _ _).mul (h _)
  · exact At.zero _

theorem Fits.mat [DecidableEq T] (b : Fits s f g) (H : Chart T) :
    Match s (mat H f) (mat H g) := by
  intro i j
  have e (k : Z T) : At s (unitV j k) (unitV j k) := by
    unfold unitV; split; exact At.one _; exact At.zero _
  simp only [Triangle.mat,of_apply,run]
  cases H.row i with
  | inl a => exact e _
  | inr m => exact b.line H m e (At.zero _)

theorem Fits.rhs (b : Fits s f g) (H : Chart T) {i j : ℂ} {k l : K}
    (a : At s i k) (c : At s j l) (z : At s u v) (n : Z T) :
    At s (rhs H f i j u n) (rhs H g k l v n) := by
  unfold Triangle.rhs
  cases H.row n with
  | inl t => rcases bits t with rfl|rfl; exact a; exact c
  | inr m => exact (b.line H m (y:=0) (x:=0) (fun _ => At.zero _) z).neg

theorem Fits.sq (b : Fits s f g) (H : Chart T) (a : ∀ i, At s (y i) (x i)) (i c) :
    At s (squares H f y i c) (squares H g x i c) :=
  (b.weight _ _).mul ((a _).mul (a _))

theorem atSqTerm (s : Place) (e a q i) :
    At s (sqTerm s.d e a q i) (sqTerm sample e a q i) := by
  unfold sqTerm
  split
  · exact ((At.pm s _).mul (atC s _ _ _)).mul (atC s _ _ _)
  · exact (At.pm s _).mul (((atC s _ _ _).pow 2).sub ((atC s _ _ _).pow 2))

theorem Fits.quad (b : Fits s f g) (H : Chart T) (q : B)
    (a : ∀ i, At s (y i) (x i)) (z : At s u v) :
    At s (quad H f q y u) (quad H g q x v) := by
  simp only [Triangle.quad,neutral,b.left,b.right]
  apply At.add
  · unfold diagTerm
    split
    · exact ((a _).mul (a _)).sub (z.mul z)
    · exact ((((atD s _).mul z).sub (a _)).mul (a _)).sub
        ((((atD s _).mul z).sub (a _)).mul (a _))
  · exact At.sum fun _ => ((atSqTerm s _ _ _ _).mul (b.sq H a _ _)).add
      ((atSqTerm s _ _ _ _).mul (b.sq H a _ _))

end SP03.Triple.Triangle

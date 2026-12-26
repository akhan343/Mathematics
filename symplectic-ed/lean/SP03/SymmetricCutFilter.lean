module
public import SP03.SymmetricCutMirror
public import SP03.OddTest

/-! The three commuting signs split every polynomial degree filtration. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open Series.Gauge.Plane.Pole.Cut.Verify.SymmetricMarks
open PrimeFiber PrimeLift
set_option maxHeartbeats 2000000

open Module MvPolynomial Window
variable {x : Params} {n : ℕ}
abbrev Q (x : Params) := Odd.Signs.cls (data x)
def through (x : Params) (n : ℕ) :=
  (words (Entry 4) ℂ n).map (Q x).toLinearMap

theorem increasing_through (x : Params) : Monotone (through x) :=
  fun _ _ h => Submodule.map_mono (increasing _ h)

theorem preserve (t : A x →+* A x) (g : ℂ ≃+* ℂ)
    (scalar : ∀ c, t (alg x c) = alg x (g c))
    (onX : ∀ i j, ∃ k l c, t (coord x i j) = alg x c * coord x k l)
    {y : A x} (h : y ∈ through x n) : t y ∈ through x n := by
  let B (m : ℕ) : Space (Entry 4) ℂ := {
    carrier := {p | t (Q x p) ∈ through x m}
    zero_mem' := by simp
    add_mem' := by
      intro p q u v
      change t (Q x (p+q)) ∈ through x m
      rw [map_add,map_add]
      exact Submodule.add_mem _ u v
    smul_mem' := by
      intro c p k
      change t (Q x (c • p)) ∈ through x m
      rw [map_smul]
      have e (z : A x) : t (c • z) = g c • t z := by
        refine (congrArg t (Algebra.smul_def c z)).trans (Eq.trans ?_ (Algebra.smul_def (g c) (t z)).symm)
        rw [map_mul,scalar]
      exact (e (Q x p)).symm ▸ (show g c • t (Q x p) ∈ through x m from
        Submodule.smul_mem _ _ k) }
  obtain ⟨p,v,rfl⟩ := h
  suffices ∀ m, words (Entry 4) ℂ m ≤ B m from this n v
  intro m
  induction m with
  | zero =>
    apply Submodule.span_le.mpr
    rintro p (rfl : p = 1)
    change t (Q x 1) ∈ through x 0
    rw [map_one,map_one]
    exact ⟨1,one_word _,map_one (Q x)⟩
  | succ m ih =>
    apply grow_le
    · exact fun _ k => increasing_through x (Nat.le_succ m) (ih k)
    rintro ⟨i,j⟩ z k
    obtain ⟨a,b,c,e⟩ := onX i j
    obtain ⟨w,r,s⟩ := (show t (Q x z) ∈ through x m from ih k)
    change Q x w = t (Q x z) at s
    change t (Q x (X (i,j) * z)) ∈ through x (m+1)
    rw [map_mul,map_mul,← s]
    change t (coord x i j) * Q x w ∈ _
    rw [e,mul_assoc,← Algebra.smul_def]
    exact Submodule.smul_mem _ _ ⟨X (a,b)*w,times r _,map_mul (Q x) _ _⟩

theorem tau_through {y : A x} (h : y ∈ through x n) : tau x y ∈ through x n :=
  preserve (tau x).toRingHom (RingEquiv.refl _) tau_alg
    (fun i j => ⟨j,i,1,by rw [map_one,one_mul]; exact tau_coord _ _⟩) h

theorem mu_through {y : A x} (h : y ∈ through x n) : mu x y ∈ through x n :=
  preserve (mu x).toRingHom (RingEquiv.refl _) mu_alg
    (fun i j => ⟨i,j,eps i * eps j,by
      rw [map_mul,mul_right_comm]; exact mu_coord _ _⟩) h

def oddAt (x : Params) (n : ℕ) := through x n ⊓ (sign x).odd
def bothAt (x : Params) (n : ℕ) := through x n ⊓ both x
def jointAt (x : Params) (n : ℕ) := through x n ⊓ joint x

theorem transpose_at (a : AlgebraicIndependent ℚ x) (n : ℕ) :
    finrank ℂ (oddAt x n) = 2 * finrank ℂ (bothAt x n) := by
  let := (length a).1
  obtain ⟨v⟩ := RowSign.exists_lift a
  have k (y) (h : y ∈ oddAt x n) : v.change y ∈ oddAt x n :=
    ⟨preserve v.change v.f v.scalar (fun i j => ⟨i,j,sg i,v.entry i j⟩) h.1,v.keep _ h.2⟩
  rw [show bothAt x n = negative (oddAt x n) (tau x) by
    simp only [oddAt,bothAt,both,negative,inf_assoc]]
  apply halves (oddAt x n) (tau x) tau2 (fun _ h => ⟨tau_through h.1,odd_tau h.2⟩) v.f v.change
    (show Function.LeftInverse v.rev.change v.change from v.undo).injective v.scalar k
  intro y h
  rw [v.exchange,odd_iff.mp (v.keep _ (odd_tau h.2))]

theorem mirror_at (a : AlgebraicIndependent ℚ x) (n : ℕ) :
    finrank ℂ (bothAt x n) = 2 * finrank ℂ (jointAt x n) := by
  let := (length a).1
  obtain ⟨t⟩ := Pair.exists_lift a
  have k (y) (h : y ∈ bothAt x n) : t.shift y ∈ bothAt x n :=
    ⟨preserve t.shift t.f t.scalar (fun i j =>
      ⟨Pair.p i,Pair.p j,Pair.c i * Pair.c j,by
        rw [map_mul,mul_right_comm]; exact t.on_coord i j⟩) h.1,t.keeps _ h.2⟩
  rw [show jointAt x n = negative (bothAt x n) (mu x) by
    simp only [jointAt,bothAt,joint,negative,inf_assoc]]
  apply halves (bothAt x n) (mu x) mu2 (fun _ h => ⟨mu_through h.1,mirror_both h.2⟩)
    t.f t.shift t.injective t.scalar k
  intro y h
  rw [t.reflect,odd_iff.mp (negative_mem.mp (t.keeps _ (mirror_both h.2))).1]

theorem at_four (a : AlgebraicIndependent ℚ x) (n : ℕ) :
    finrank ℂ (oddAt x n) = 4 * finrank ℂ (jointAt x n) := by
  rw [transpose_at a,mirror_at a]
  ring

#print axioms at_four

end SP03.SymmetricCut
end

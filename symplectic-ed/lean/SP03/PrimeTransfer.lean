module
public import SP03.PrimeUnique
public import Mathlib.Tactic.NormNum.Prime

/-! A simple-root certificate over one prime field implies a generic
lower bound. The same embedding into the complex numbers is used for
the entire list, with the prescribed integer datum unchanged. -/
@[expose] public section
noncomputable section
namespace SP03.PrimeLift
open Matrix
variable {m p : ℕ}

variable {ι : Type} {R S : Type} [CommRing R] [CommRing S]

theorem map_simple (f : R →+* S) (i : Function.Injective f)
    {U X : Mat m R} (h : Simple U X) : Simple (f.mapMatrix U) (f.mapMatrix X) := by
  rw [Simple,← eqs_map,h.1,map_zero,← jac_map,← RingHom.map_det]
  exact ⟨rfl,(i.ne h.2).trans_eq (map_zero f)⟩

def data (U : Mat m ℤ) : ComplexMat m := (Int.castRingHom ℂ).mapMatrix U

variable [Fact p.Prime]

theorem complex_list {U : Mat m ℤ} {X : ι → Mat m (ZMod p)} (i : Function.Injective X)
    (h : ∀ j, Simple (reduce p U) (X j)) :
    ∃ Z : ι → ComplexMat m, Function.Injective Z ∧
      ∀ j, critical (data U) (Z j) ∧ Function.Injective (linOp (data U) (Z j)) := by
  choose Y r s using fun j => exists_lift (h j)
  obtain ⟨f,b⟩ := integral_embedding p
  refine ⟨fun j => f.mapMatrix (Y j),?_,fun j => ?_⟩
  · intro j k e
    have a : Y j=Y k := Matrix.map_injective b e
    exact i (by rw [← r,← r,a])
  · have q := map_simple f b (s j)
    rw [map_integral] at q
    exact complex_point q

theorem lower_bound {U : Mat m ℤ} {t : ℕ} {X : Fin t → Mat m (ZMod p)}
    (i : Function.Injective X) (h : ∀ j, Simple (reduce p U) (X j)) : t ≤ edDegree m := by
  obtain ⟨Z,k,g⟩ := complex_list i h
  exact regular_lower _ Z k (fun j => (g j).1)
    fun j => regular_of_surj (LinearMap.surjective_of_injective (g j).2)

theorem generic_bound {U : Mat m ℤ} {t d : ℕ} {X : Fin t → Mat m (ZMod p)}
    (i : Function.Injective X) (h : ∀ j, Simple (reduce p U) (X j)) (a : GenericCount m d) :
    t ≤ d := (lower_bound i h).trans_eq (generic_iff_degree.mp a)

def diagonalExample : Mat 4 ℤ :=
  diagonal (Sum.elim ![9664,5653,9730,3360] ![10,21,924,1982])

/-- Interface for the external replay. The list itself is checked outside Lean. -/
theorem example_transfer {t : ℕ} {X : Fin t → Mat 4 (ZMod 10007)}
    (i : Function.Injective X) (h : ∀ j, Simple (reduce 10007 diagonalExample) (X j)) :
    t ≤ edDegree 4 ∧ ∃ Z : Fin t → ComplexMat 4, Function.Injective Z ∧
      ∀ j, critical (data diagonalExample) (Z j) ∧
        Function.Injective (linOp (data diagonalExample) (Z j)) := by
  have : Fact (Nat.Prime 10007) := ⟨by norm_num⟩
  exact ⟨lower_bound i h,complex_list i h⟩

end SP03.PrimeLift

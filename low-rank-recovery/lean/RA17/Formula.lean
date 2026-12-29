import RA17.Energy
import RA17.Bounds
import RA17.Diagonal

/-! Executable formula and constructive upper and lower certificates.
No input polynomial, real comparison, or oracle occurs in the algorithm. -/
namespace RA17
variable {d r m N S : ℕ}

def scale (d r m : ℕ) : ℕ :=
  denominator (m*(d*d)) (d*d) (degreeCap r) (massCap d r m)

def sizeAt (d r m S : ℕ) : ℕ := mesh S (degreeCap r) (massCap d r m)
def size (d r m : ℕ) : ℕ := sizeAt d r m (scale d r m)

def rowOK (r S : ℕ) (x : Probe d m → Label N) : Bool :=
  decide (∀ y : Entry d → Label N, (S:ℚ)⁻¹/2 < energy r (node ∘ x) (node ∘ y))

def test (d r m : ℕ) : Bool :=
  decide (∃ x : Probe d m → Label (size d r m), rowOK r (scale d r m) x = true)

def count (d r : ℕ) : ℕ :=
  ((Finset.range (d^2)).filter fun m => test d r m = false).card

def improves (d r : ℕ) : Bool :=
  let b := d^2 - (d-2*r)^2
  decide (0 < b) && test d r (b-1)

def optimalLabels (d r : ℕ) :=
  let m := count d r
  Finset.univ.filter (fun x : Probe d m → Label (size d r m) => rowOK r (scale d r m) x = true)

def integerProbes (x : Probe d m → Label N) : Fin m → Matrix (Fin d) (Fin d) ℤ :=
  fun i => Matrix.of fun j k => ((x (i,j,k)).val : ℤ) - N

theorem scale_pos (d r m : ℕ) : 0 < scale d r m := denom_pos ..

theorem row_iff {x : Probe d m → Label N} :
    rowOK r S x = true ↔ Pass (residual d r m) S N x := by
  rw [rowOK,decide_eq_true_eq]
  unfold Pass
  apply forall_congr'
  intro y
  rw [score_residual, ← Rat.cast_lt (K := ℝ)]
  rw [Rat.cast_div, Rat.cast_inv, Rat.cast_natCast, Rat.cast_ofNat]
  have he := map_energy (Rat.castHom ℝ) r (node ∘ x) (node ∘ y)
  exact iff_of_eq (congrArg (_ < ·) he)

theorem row_uniform {x : Probe d m → Label (sizeAt d r m S)}
    (hs : 0 < S) (h : rowOK r S x = true) : Uniform r (unflatten (point x)) := by
  rw [uniform_energy]
  intro y hy
  rw [← score_residual]
  exact pass_sound (residual_budget ..) hs (row_iff.mp h) _ hy

theorem integer_uniform {x : Probe d m → Label (sizeAt d r m S)}
    (hs : 0 < S) (h : rowOK r S x = true) :
    Uniform r (fun i => (integerProbes x i).map (Int.cast : ℤ → ℝ)) := by
  let N := sizeAt d r m S
  have hn : (N:ℝ) ≠ 0 := (Nat.cast_pos.mpr (mesh_pos hs _ _)).ne'
  have he : (fun i => (integerProbes x i).map (Int.cast : ℤ → ℝ)) =
      (N : ℝ) • unflatten (point x) := by
    funext i
    ext j k
    simp only [integerProbes, Matrix.map_apply, Matrix.of_apply, Int.cast_sub, Int.cast_natCast,
      Pi.smul_apply, Matrix.smul_apply, unflatten, point, node_cast, smul_eq_mul]
    exact (mul_div_cancel₀ _ hn).symm
  rw [he,uniform_iff]
  intro X hr hX
  rw [measure_scale,smul_eq_zero] at hX
  exact (uniform_iff _).mp (row_uniform hs h) _ hr (hX.resolve_left hn)

theorem test_iff : test d r m = true ↔ Achievable d r m := by
  rw [test,decide_eq_true_eq]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,row_uniform (scale_pos ..) hx⟩
  · intro ha
    have e : Probe d m ≃ Fin (m*(d*d)) := Fintype.equivFinOfCardEq (by simp [Probe,Entry])
    have f : Entry d ≃ Fin (d*d) := Fintype.equivFinOfCardEq (by simp [Entry])
    have h := margin (residual_budget d r m) e f (achievable_wins.mp ha)
    obtain ⟨x,hx⟩ := pass_complete (residual_budget d r m) (scale_pos d r m) h
    exact ⟨x,row_iff.mpr hx⟩

theorem obstruction_iff : test d r m = false ↔
    ∀ A : Fin m → Mat d, ∃ X Y, X.rank ≤ r ∧ Y.rank ≤ r ∧ measure A X = measure A Y ∧ X ≠ Y := by
  rw [← Bool.not_eq_true, test_iff]
  simp only [Achievable,Uniform]
  push Not
  rfl

theorem count_eq_mu (d r : ℕ) : count d r = mu d r := by
  have he : ((Finset.range (d^2)).filter fun m => test d r m = false) =
      Finset.range (mu d r) := by
    ext m
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range, ← Bool.not_eq_true,
      test_iff, achievable_iff, not_le]
    exact ⟨And.right,fun hm => ⟨hm.trans_le (mu_le_sq ..), hm⟩⟩
  rw [count,he,Finset.card_range]

theorem improves_iff : improves d r = true ↔ mu d r < d^2 - (d-2*r)^2 := by
  simp only [improves,Bool.and_eq_true,decide_eq_true_eq,test_iff,achievable_iff]
  omega

theorem optimal_nonempty (d r : ℕ) : (optimalLabels d r).Nonempty := by
  have ht : test d r (count d r) = true := test_iff.mpr ((count_eq_mu d r).symm ▸ achievable_mu d r)
  rw [test,decide_eq_true_eq] at ht
  obtain ⟨x,hx⟩ := ht
  exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩

theorem optimal_sound {x} (hx : x ∈ optimalLabels d r) :
    Uniform r (fun i => (integerProbes x i).map (Int.cast : ℤ → ℝ)) :=
  integer_uniform (scale_pos ..) (Finset.mem_filter.mp hx).2

theorem no_smaller (h : m < count d r) (A : Fin m → Mat d) :
    ∃ X Y : Mat d, X.rank ≤ r ∧ Y.rank ≤ r ∧ measure A X = measure A Y ∧ X ≠ Y := by
  apply obstruction_iff.mp _ A
  rw [← Bool.not_eq_true, test_iff, achievable_iff,not_le]
  rwa [count_eq_mu] at h

#print axioms row_iff
#print axioms row_uniform
#print axioms integer_uniform
#print axioms test_iff
#print axioms obstruction_iff
#print axioms count_eq_mu
#print axioms improves_iff
#print axioms optimal_nonempty
#print axioms optimal_sound
#print axioms no_smaller
end RA17

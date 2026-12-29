import RA17.Classification

/-! The finite formula with the sensing predicate expanded to ordinary matrices.
Every minimum cover works with the integer coordinates of the common grid. -/

namespace RA17
open Matrix
open Graph

theorem Graph.width_eq (d r : ℕ) :
    width d r = (2*order d r+1)^(d^2)+1 := by
  simp [width,Sieve.bits,Vertex,Label,Entry,sq]

theorem Graph.integer_sound {d r m : ℕ} (hm : m ≤ d^2)
    {x : Fin m → Vertex d (order d r)} (h : Hits r (common d r) x) :
    Uniform r (fun i => (integerProbes (Function.uncurry x) i).map (Int.cast : ℤ → ℝ)) := by
  let N := order d r
  have hn : (N:ℝ) ≠ 0 := (Nat.cast_pos.mpr (mesh_pos (common_pos d r)
    (degreeCap r) (massCap d r (d^2)))).ne'
  have he : (fun i => (integerProbes (Function.uncurry x) i).map (Int.cast : ℤ → ℝ)) =
      (N : ℝ) • unflatten (point (Function.uncurry x)) := by
    funext i
    ext j k
    simp only [integerProbes, Matrix.map_apply, Matrix.of_apply, Int.cast_sub, Int.cast_natCast,
      Pi.smul_apply, Matrix.smul_apply, unflatten, point, node_cast, smul_eq_mul]
    exact (mul_div_cancel₀ _ hn).symm
  rw [he,uniform_iff]
  intro X hr hX
  rw [measure_scale,smul_eq_zero] at hX
  exact (uniform_iff _).mp (sound hm h) _ hr (hX.resolve_left hn)

theorem trace_classification (d r : ℕ) :
    (∃ A : Fin (answer d r) → Matrix (Fin d) (Fin d) ℤ,
      ∀ X Y : Matrix (Fin d) (Fin d) ℝ, X.rank ≤ r → Y.rank ≤ r →
        (∀ i, trace (((A i).map (Int.cast : ℤ → ℝ))ᵀ * X) =
              trace (((A i).map (Int.cast : ℤ → ℝ))ᵀ * Y)) → X = Y) ∧
    (∀ m < answer d r, ∀ A : Fin m → Matrix (Fin d) (Fin d) ℝ,
      ∃ X Y : Matrix (Fin d) (Fin d) ℝ, X.rank ≤ r ∧ Y.rank ≤ r ∧
        (∀ i, trace ((A i)ᵀ * X) = trace ((A i)ᵀ * Y)) ∧ X ≠ Y) := by
  obtain ⟨⟨A,hA⟩,h⟩ := classification d r
  refine ⟨⟨A,fun X Y hx hy he => hA X Y hx hy (funext he)⟩,?_⟩
  intro m hm B
  obtain ⟨X,Y,hx,hy,he,hne⟩ := h m hm B
  exact ⟨X,Y,hx,hy,fun i => congrFun he i,hne⟩

#print axioms Graph.width_eq
#print axioms Graph.integer_sound
#print axioms trace_classification

end RA17

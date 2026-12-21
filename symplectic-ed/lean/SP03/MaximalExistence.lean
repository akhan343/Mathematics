module
public import SP03.MaximalNormal

/-! Lifting every full-rank point of the central cone. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m : ℕ} {U Z V H K : ComplexMat m} {L : Type} [Field L]

theorem linear_of_self [CharZero L] {W A : Mat m L} {s : L}
    (n : s ≠ 0) (w : Sp W) (e : sharp (s • W) * A = sharp A * (s • W)) :
    linearCrit A (flipJ W) := by
  rw [sharp_smul,Matrix.smul_mul,Matrix.mul_smul] at e
  have b : sharp (sharp W * A) = sharp W * A := by
    rw [sharp_mul,sharp_sharp]
    exact (smul_right_injective _ n e).symm
  have c := (linear_back w b).1
  rwa [← Matrix.mul_assoc,mul_eq_one_comm.mp (sharp_sp.mp w),one_mul] at c

theorem build_maximal [CharZero L] {H K V : Mat m L}
    (a : Mate H K) (n : Normal H V) (s : L) (nz : s ≠ 0) :
    ∃ X : Mat m L, linearCrit (V + s • (s • (K*sharp V*K))) X ∧
      s • X = flipJ H + s • (s • flipJ K) := by
  have b : Bridge H 0 K 1 := ⟨a.hh,a.kk,by simp,by simp,by simp,a.right⟩
  have w := b.symplectic s nz
  rw [add_zero] at w
  refine ⟨_,linear_of_self nz w ?_,?_⟩
  · rw [smul_add,smul_inv_smul₀ nz,smul_smul,smul_smul]
    exact deform_normal a n _
  · rw [flip_add,flip_smul,flip_smul,smul_add,smul_inv_smul₀ nz]

theorem maximal_exists (a : AlgebraicIndependent ℚ (flat U)) (c : central U Z)
    (l : Z.rank = m) : Nonempty (Above U Z) := by
  obtain ⟨K,k⟩ := maximal_mate c l
  let V := U-Z
  let C := K*sharp V*K
  obtain ⟨f,h,e⟩ := straighten a 0 (flipJ K + C)
  obtain ⟨X,t,y⟩ := build_maximal (k.map f) ((central_normal c).map f) parameter nonzero
  rw [map_flip,flip_flip,← map_flip] at y
  have q : scale X = f.mapMatrix Z + scale (scale (f.mapMatrix (flipJ K))) := y
  have u : f.mapMatrix Z + f.mapMatrix V = f.mapMatrix U := by
    rw [← map_add,show Z+V=U by unfold V; abel]
  rw [map_zero,zero_add,map_add] at e
  have r : input U X = f.mapMatrix V + scale (scale (f.mapMatrix C)) := by
    rw [input,← e,q,← u]
    have add (L M : Mat m F) : scale (L+M) = scale L + scale M := by
      ext i j : 1
      exact mul_add parameter (L i j) (M i j)
    rw [add,add]
    abel
  have d : critical (rescaled U) X := by
    apply (input_linear nonzero (datum U) X).mpr
    change linearCrit (input U X) X
    rw [r,show C = _ from rfl,map_mul,map_mul,map_sharp]
    exact t
  exact ⟨X,d,by rw [limit,q,part_add,(h Z).2,(h _).1.scaled.drops,add_zero]⟩

end SP03.Series
end

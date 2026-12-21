module
public import SP03.Lagrangian

/-! A quadratic extension of every normal vector at a Lagrangian limit. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m : ℕ} {U Z V H K E : ComplexMat m} {L : Type} [Field L]

structure Normal (H V : Mat m L) : Prop where
  left : sharp H * V = sharp V * H
  right : V * sharp H = H * sharp V

theorem side_skew (s : side U Z) : skew ((U-Z)ᵀ * Z * std m ℂ) := by
  apply trace_test.mp
  intro W h
  rw [Matrix.mul_assoc _ (std m ℂ),Matrix.mul_assoc]
  exact s.2 _ (lie_iff.mpr ⟨W,h,rfl⟩)

theorem central_normal (c : central U Z) : Normal (flipJ Z) (U-Z) := by
  have l := side_skew c.1
  have r := side_skew c.2
  rw [skew,transpose_mul,transpose_mul,transpose_transpose,std_transpose,neg_mul,neg_inj] at l
  rw [← transpose_sub,transpose_transpose,skew,transpose_mul,transpose_mul,transpose_transpose,
    std_transpose,neg_mul,neg_inj] at r
  constructor
  · rw [sharp_flip,sharp,flipJ,neg_mul,neg_mul]
    have t := congrArg (std m ℂ * ·) l
    simp only [← Matrix.mul_assoc,std_square,neg_mul,one_mul] at t
    simpa only [Matrix.mul_assoc,← Matrix.mul_assoc (std m ℂ) (std m ℂ),std_square,
      neg_mul,one_mul,mul_neg,neg_neg] using t
  · have t := congrArg (· * std m ℂ) r
    simp only [Matrix.mul_assoc,std_square,mul_neg,mul_one] at t
    rw [sharp_flip,sharp,flipJ,mul_neg,mul_neg]
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc (std m ℂ) (std m ℂ),std_square,
      neg_mul,one_mul,mul_neg,neg_neg]
    exact t.symm

theorem central_isotropic (c : central U Z) :
    sharp (flipJ Z)*flipJ Z = 0 ∧ flipJ Z*sharp (flipJ Z) = 0 := by
  have t : Z*std m ℂ*Zᵀ=0 := by simpa only [transpose_transpose] using c.2.1
  rw [sharp_flip,flipJ,neg_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,c.1.1,
    zero_mul,neg_zero,mul_neg,Matrix.mul_assoc (std m ℂ) Z,Matrix.mul_assoc (std m ℂ),t,mul_zero,neg_zero]
  exact ⟨rfl,rfl⟩

structure Mate (H K : Mat m L) : Prop where
  hh : sharp H * H = 0
  kk : sharp K * K = 0
  right : sharp H * K + sharp K * H = 1
  left : H * sharp K + K * sharp H = 1

theorem maximal_mate (c : central U Z) (l : Z.rank=m) :
    ∃ K, Mate (flipJ Z) K := by
  obtain ⟨h,w⟩ := central_isotropic c
  have r : (flipJ Z).rank = m := by
    rw [← rank_sharp,sharp_flip,Matrix.rank_neg,rank_transpose,l]
  obtain ⟨K,k,p,q,_⟩ := lagrange_partner r h w
  exact ⟨K,h,k,p,q⟩

theorem Mate.map (a : Mate H K) (f : ℂ →+* L) : Mate (f.mapMatrix H) (f.mapMatrix K) := by
  constructor
  · simpa only [map_sharp,map_mul,map_zero] using congrArg f.mapMatrix a.hh
  · simpa only [map_sharp,map_mul,map_zero] using congrArg f.mapMatrix a.kk
  · simpa only [map_sharp,map_mul,map_add,map_one] using congrArg f.mapMatrix a.right
  · simpa only [map_sharp,map_mul,map_add,map_one] using congrArg f.mapMatrix a.left

theorem Normal.map (a : Normal H V) (f : ℂ →+* L) : Normal (f.mapMatrix H) (f.mapMatrix V) :=
  ⟨by simpa only [map_sharp,map_mul] using congrArg f.mapMatrix a.left,
   by simpa only [map_sharp,map_mul] using congrArg f.mapMatrix a.right⟩

theorem deform_normal {H K V : Mat m L} (a : Mate H K) (n : Normal H V) (x : L) :
    sharp (H + x • K) * (V + x • (K*sharp V*K)) =
      sharp (V + x • (K*sharp V*K)) * (H + x • K) := by
  have t : sharp K * V + sharp H * (K * sharp V * K) =
      sharp V * K + sharp K * V * sharp K * H := by
    have k : sharp K * V * sharp K * H =
        sharp K * V - sharp K * H * sharp V * K := by
      conv => lhs; rw [Matrix.mul_assoc _ (sharp K),eq_sub_of_add_eq' a.right,Matrix.mul_sub,mul_one,
        Matrix.mul_assoc (sharp K),← Matrix.mul_assoc V,n.right]
      simp only [Matrix.mul_assoc]
    rw [k,← Matrix.mul_assoc,← Matrix.mul_assoc,eq_sub_of_add_eq a.right,
      Matrix.sub_mul,one_mul,Matrix.sub_mul]
    abel
  simp only [sharp_add,sharp_smul,sharp_mul,sharp_sharp,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,n.left,Matrix.mul_assoc,← Matrix.mul_assoc (sharp K) K,a.kk,zero_mul,mul_zero,
    smul_zero,add_zero]
  simp only [Matrix.mul_assoc] at t
  linear_combination (norm := module) x • t

end SP03.Series
end

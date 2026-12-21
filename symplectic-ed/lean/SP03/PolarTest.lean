module
public import SP03.PolarChart
public import SP03.TripleIndependent

/-! A chart test at infinity that permits a nonempty projective zero set. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Polar.Chart
open Matrix Gauge.Plane.Pole
variable {m : ℕ} {W P H : ComplexMat m}

open Cut PrimeFiber PrimeLift
set_option maxHeartbeats 500000

theorem regular (a : Clean W) (b : Clean Wᵀ) (c : central 0 W) :
    Full W ∧ W*Wᵀ=0 ∧ Rigid W := by
  have s : side 0 Wᵀ := by simpa only [transpose_zero] using c.2
  have j := (central_side_eq.mp s).1
  rw [transpose_transpose] at j
  obtain ⟨B,t⟩ := split b (by rw [transpose_transpose]; exact c.1)
  rw [transpose_transpose] at t
  have f : Full W := ⟨B,pivot Wᵀ,by rw [add_comm]; exact t⟩
  obtain ⟨Q,z⟩ := split a s
  refine ⟨f,gram_zero a s,pivot W,Q,inner a j,z,?_⟩
  intro H h u g k
  obtain ⟨A,e⟩ := supported f h u
  have x : W*(pivot W*H)=H := by
    rw [e,← Matrix.mul_assoc,← Matrix.mul_assoc,inner a j]
  have r := a.trivial (pivot W*H) (by
    refine ⟨?_,?_,?_,?_⟩
    · rw [← Matrix.mul_assoc,pivot_top]
    · rw [x,h]
    · change (W*std m ℂ*(pivot W*H))ᵀ=W*std m ℂ*(pivot W*H)
      rw [← Matrix.mul_assoc,transpose_mul,h,k]
    · rw [x]; exact g)
  exact x.symm.trans (by rw [r,Matrix.mul_zero])

variable {K L : Type} [CommRing K] [CommRing L]
variable {Y A : Mat m K}

theorem top_map (f : K →+* L) :
    f.mapMatrix (top m K)=top m L := by
  ext i j
  cases i <;> cases j <;> simp [top,Matrix.one_apply,apply_ite f]

theorem j_map (f : K →+* L) :
    f.mapMatrix (Compress.J₀ m K)=Compress.J₀ m L := by
  rw [Compress.J₀,Compress.J₀,map_neg,RingHom.mapMatrix_apply,Matrix.map_J]

theorem Kernel.map (h : Kernel Y A) (f : K →+* L) :
    Kernel (f.mapMatrix Y) (f.mapMatrix A) := by
  have tr (X : Mat m K) : f.mapMatrix Xᵀ=(f.mapMatrix X)ᵀ := rfl
  obtain ⟨s,a,b,c⟩ := h
  replace s := congrArg f.mapMatrix s
  replace a := congrArg f.mapMatrix a
  replace b := congrArg f.mapMatrix b
  replace c := congrArg f.mapMatrix c
  simp only [tr,map_mul,j_map,top_map] at s a b c
  exact ⟨s,a,b,c⟩

theorem reflect_kernel {f : K →+* L} (i : Function.Injective f)
    (h : Kernel (f.mapMatrix Y) (f.mapMatrix A)) : Kernel Y A := by
  have tr (X : Mat m K) : f.mapMatrix Xᵀ=(f.mapMatrix X)ᵀ := rfl
  have inj : Function.Injective (f.mapMatrix : Mat m K → Mat m L) := Matrix.map_injective i
  constructor <;> apply inj <;> simp only [tr,map_mul,top_map,j_map]
  · exact h.support
  · exact h.symm
  · exact h.intertwine
  · exact h.commute

theorem cancel {F : Type} [Field F] {x y : F} (u : x≠0) (v : y≠0)
    {Z B : Mat m F} (t : Kernel (x • Z) (y • B)) : Kernel Z B := by
  obtain ⟨s,a,b,c⟩ := t
  simp only [Matrix.mul_smul,Matrix.smul_mul,transpose_smul] at s a b c
  have z := smul_right_injective (Mat m F) u
  have r := smul_right_injective (Mat m F) v
  exact ⟨r s,z (r a),z (r b),z (r c)⟩

end SP03.Series.Polar.Chart
end

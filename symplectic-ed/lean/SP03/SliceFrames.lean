module
public import SP03.SliceGuard

/-! Normalized frames using the ordinary transpose on the simple spectral locus. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Slice
open Matrix
variable {m r : ℕ} {R : Type} [CommRing R]
variable {U Z : ComplexMat m} {A B : Thin m r}

def Separate (d : Fin r → R) := ∀ i j, i ≠ j → IsUnit (d i - d j)

theorem separate {d : Fin r → ℂ} (h : Function.Injective d) : Separate d :=
  fun _ _ ne => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (h.ne ne))

theorem diagonal_of {L : Sq r R} {d : Fin r → R} (s : Separate d)
    (b : L * diagonal d = diagonal d * L) :
    L = diagonal (fun i => L i i) := by
  ext i j
  by_cases e : i=j
  · subst j
    rw [diagonal_apply_eq]
  rw [diagonal_apply_ne _ e]
  have t := congrArg (fun M => M i j) b
  change (L * diagonal d) i j = (diagonal d * L) i j at t
  rw [mul_diagonal,diagonal_mul,mul_comm] at t
  apply (s i j e).mul_left_cancel
  rw [mul_zero,sub_mul,t,sub_self]

theorem rescale {W : Thin m r} {d : Fin r → ℂ}
    (p : Z*Zᵀ*W = W * diagonal d) (i : Function.Injective d)
    (u : IsUnit (Wᵀ * W).det) :
    ∃ D : Sq r ℂ, (W*D)ᵀ * (W*D) = 1 ∧ Z*Zᵀ*(W*D) = W*D*diagonal d := by
  let b := Wᵀ * W
  have k : b * diagonal d = diagonal d * b := by
    have a : Wᵀ*(Z*Zᵀ)=diagonal d * Wᵀ := by
      simpa only [transpose_mul,transpose_transpose,diagonal_transpose] using
        congrArg Matrix.transpose p
    rw [show b=Wᵀ*W by rfl,Matrix.mul_assoc,← p,← Matrix.mul_assoc,a,Matrix.mul_assoc]
  have e := diagonal_of (separate i) k
  have n : ∀ j, b j j ≠ 0 := by
    change IsUnit b.det at u
    rw [e,det_diagonal,isUnit_iff_ne_zero,Finset.prod_ne_zero_iff] at u
    exact fun j => u j (Finset.mem_univ _)
  choose v hv using fun j => IsAlgClosed.exists_pow_nat_eq (b j j)⁻¹ (n:=2) (by decide)
  refine ⟨diagonal v,?_,?_⟩
  · rw [transpose_mul,diagonal_transpose,Matrix.mul_assoc,← Matrix.mul_assoc Wᵀ,show Wᵀ * W=b from rfl,e,
      diagonal_mul_diagonal,diagonal_mul_diagonal,← diagonal_one]
    apply congrArg diagonal
    funext j
    change v j * (b j j * v j) = 1
    rw [← mul_assoc,mul_comm (v j),mul_assoc,← pow_two,hv,mul_inv_cancel₀ (n j)]
  · rw [← Matrix.mul_assoc,p,Matrix.mul_assoc,Matrix.mul_assoc,
      diagonal_mul_diagonal,diagonal_mul_diagonal]
    apply congrArg (W * ·)
    apply congrArg diagonal
    exact funext fun j => mul_comm _ _

structure Normal (Z : ComplexMat m) (A B : Thin m r) (d : Fin r → ℂ) : Prop where
  prod : Z=A*Bᵀ
  norm : Aᵀ*A=1
  gram : Bᵀ*B=diagonal d
  reg : IsUnit (diagonal d).det
  sep : Function.Injective d

theorem normal_exists (h : r ≤ m) (a : AlgebraicIndependent ℚ (flat U))
    (c : central U Z) (e : Z.rank=r) :
    ∃ (A B : Thin m r) (d : Fin r → ℂ), Normal Z A B d := by
  let E := incl h ℂ
  have t : IsUnit (Eᵀ*Z*E).det := by
    rw [block,isUnit_iff_ne_zero]
    exact ((corner_rank_eq a c h).mp e).1
  let P := first E Z
  let Q := second E Z
  have x : Chart E Z P Q := chart e t
  obtain ⟨H,d,w,i,k,l,g⟩ := generic_basis a c x
  have z : Z*Zᵀ*(P*H) = P*H*diagonal d := by
    rw [x.prod,transpose_mul,transpose_transpose]
    simpa only [Matrix.mul_assoc] using congrArg (fun M => P*M) g
  have b : IsUnit ((P*H)ᵀ*(P*H)).det := by
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Pᵀ,det_mul,det_mul,det_transpose]
    exact w.mul (l.mul w)
  obtain ⟨D,j,p⟩ := rescale z i b
  let A := P*H*D
  have v : A*Aᵀ*P = P := by
    have s : H*D*(Aᵀ*P) = 1 := by
      apply mul_eq_one_comm.mp
      rw [Matrix.mul_assoc,← Matrix.mul_assoc P]
      exact j
    calc
      _ = P*(H*D*(Aᵀ*P)) := by simp only [A,Matrix.mul_assoc]
      _ = P := by rw [s,Matrix.mul_one]
  refine ⟨A,Zᵀ*A,d,?_,j,?_,k,i⟩
  · rw [transpose_mul,transpose_transpose,← Matrix.mul_assoc,x.prod,← Matrix.mul_assoc,v]
  · rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,← Matrix.mul_assoc Z,p,
      ← Matrix.mul_assoc,j,Matrix.one_mul]

end SP03.Series.Gauge.Slice
end

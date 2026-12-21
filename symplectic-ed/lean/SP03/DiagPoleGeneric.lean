module
public import SP03.DiagPoleCoordinates

/-! Every independent diagonal is realized by the explicit paired frames. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPole
open Matrix Gauge.Plane.Pole
set_option maxHeartbeats 2500000

variable {d : I → ℂ}

theorem pair_exists (v : AlgebraicIndependent ℚ d) (i k : Fin 4) (n : i≠k) :
    ∃ p : Pair, p.a=d (.inl i) ∧ p.c=d (.inl k) ∧ p.b=d (.inr i) ∧ p.d=d (.inr k) := by
  obtain ⟨u,f,r⟩ := Gauge.Plane.distinct_data v
  have a (l : Fin 4) : d (.inr l)^2 - d (.inl l)^2 ≠ 0 := by
    rw [sq,sq]
    exact sub_ne_zero.mpr (f.ne Sum.inr_ne_inl)
  obtain ⟨x,b⟩ := IsAlgClosed.exists_pow_nat_eq ((d (.inr i)^2 - d (.inl i)^2)⁻¹)
    (n:=2) (by decide)
  obtain ⟨y,c⟩ := IsAlgClosed.exists_pow_nat_eq (-((d (.inr k)^2 - d (.inl k)^2)⁻¹))
    (n:=2) (by decide)
  have s : d (.inl i)^2+d (.inr i)^2 - (d (.inl k)^2+d (.inr k)^2) ≠ 0 := by
    intro h
    obtain ⟨δ,w⟩ := independent_free v (fun j => if j=Sum.inl i then 1 else 0)
    have l := congrArg δ h
    simp [sq,Derivation.leibniz,w,n.symm,u] at l
  exact ⟨⟨_,_,_,_,x,y,by rw [b,mul_inv_cancel₀ (a i)],by rw [c,mul_neg,mul_inv_cancel₀ (a k)],
    sub_ne_zero.mpr (r.ne n.symm),s⟩,rfl,rfl,rfl,rfl⟩

theorem switch_orth (K : Type) [Field K] : (switch K)ᵀ * switch K=1 := by
  have b := switched (1 : M K)
  rw [Matrix.mul_one] at b
  rw [b]
  ext i k
  simp [Matrix.one_apply]

theorem local_D (v : AlgebraicIndependent ℚ d) :
    ∃ p q : Pair, (switch ℂ)ᵀ * diagonal d * switch ℂ=double p.D q.D := by
  obtain ⟨p,a,b,c,l⟩ := pair_exists v 0 1 (by decide)
  obtain ⟨q,f,g,r,s⟩ := pair_exists v 2 3 (by decide)
  refine ⟨p,q,?_⟩
  rw [switched]
  have k : (diagonal d).submatrix order order=diagonal (d ∘ order) := by
    ext i k
    simp [diagonal_apply]
  rw [k]
  have w (i : I) : d (order i)=Sum.elim ![p.a,p.c,p.b,p.d] ![q.a,q.c,q.b,q.d] i := by
    rcases i with i|i <;> fin_cases i <;> simp [order,re,a,b,c,l,f,g,r,s]
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [diagonal_apply,double,Pair.D,w]

theorem join_frames (p q : Pair) (a : M ℂ) (orth : aᵀ*a=1)
    (stdOk : aᵀ * std 4 ℂ * a = double j j)
    (w : aᵀ * diagonal d * a=double p.D q.D) :
    Frame (a * double p.L q.L) (a * double p.R q.R) e ∧
      diagonal d * (a * double p.R q.R) =
      (a * double p.L q.L) * double (p.config.finitePart e) (q.config.finitePart e) := by
  have k : a * aᵀ=1 := mul_eq_one_comm.mp orth
  have b (B V : M ℂ) : (a*B)ᵀ * V * (a*B) = Bᵀ * (aᵀ*V*a) * B := by
    simp only [transpose_mul, Matrix.mul_assoc]
  have c (V : M ℂ) : V * a = a * (aᵀ * V * a) := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,k,Matrix.one_mul]
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · rw [b,stdOk,dbl_tr,dbl_mul,dbl_mul,p.lag,q.lag]
  · rw [b,stdOk,dbl_tr,dbl_mul,dbl_mul,p.alt,q.alt]
  · rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc aᵀ,orth,Matrix.one_mul,
      dbl_tr,dbl_mul,p.metric,q.metric]
  · rw [← Matrix.mul_assoc,c,stdOk,Matrix.mul_assoc,dbl_mul,p.eig,q.eig,
      Matrix.mul_assoc,H,dbl_mul]
  · rw [← Matrix.mul_assoc,c,w,Matrix.mul_assoc,dbl_mul,p.realize,q.realize,
      Matrix.mul_assoc,dbl_mul]

theorem frames (v : AlgebraicIndependent ℚ d) :
    ∃ (L R : M ℂ) (x y : Plan ℂ), Frame L R e ∧
      diagonal d * R = L * double (x.finitePart e) (y.finitePart e) := by
  obtain ⟨p,q,w⟩ := local_D v
  obtain ⟨f,t⟩ := join_frames p q (switch ℂ) (switch_orth _) local_std w
  exact ⟨_,_,_,_,f,t⟩

end SP03.Series.DiagPole
end

module
public import SP03.GaugeRing

/-! An envelope argument over rings with nilpotents. Commuting
differentiations test an infinitesimal solution with arbitrary data. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge
open Matrix
variable {m r : ℕ} {R : Type} [CommRing R]

variable {ι κ ν : Type} {J U : Mat m R} {A B E : Tall m r R} {S T : Sq r R} {a : R}

def Leib (d : R →+ R) := ∀ x y, d (x*y)=d x*y+x*d y
def diff (d : R →+ R) (A : Matrix ι κ R) := A.map d

theorem dmul {d : R →+ R} (u : Leib d) [Fintype κ] (X : Matrix ι κ R) (Y : Matrix κ ν R) :
    diff d (X*Y)=diff d X*Y + X*diff d Y := by
  ext
  simp [diff,Matrix.mul_apply,map_sum,u _,Finset.sum_add_distrib]

theorem dtr (d : R →+ R) (X : Matrix ι κ R) : diff d Xᵀ=(diff d X)ᵀ := rfl
theorem dnil (d : R →+ R) : diff d (0 : Matrix ι κ R)=0 := Matrix.map_zero _ (map_zero d)
theorem dsub (d : R →+ R) (X Y : Matrix ι κ R) :
    diff d (X-Y)=diff d X - diff d Y := Matrix.map_sub d (map_sub d) _ _

theorem dtrace [Fintype ι] (d : R →+ R) (X : Matrix ι ι R) :
    d X.trace = (diff d X).trace := by simp [diff,trace,map_sum]

theorem orth_variation (h : a*2=1) (j : Jᵀ = -J)
    {d : R →+ R} (u : Leib d) (q : diff d J=0)
    (i : Aᵀ*J*A=0) (s : Sᵀ = -S) : ((J*A*S)ᵀ * diff d A).trace = 0 := by
  have t := congrArg (diff d) i
  rw [dmul u,dmul u,dtr,dnil,q,Matrix.mul_zero,add_zero] at t
  have e : (Aᵀ*J*diff d A)ᵀ=Aᵀ*J*diff d A := by
    rw [transpose_mul,transpose_mul,j,transpose_transpose,Matrix.neg_mul,Matrix.mul_neg,
      ← Matrix.mul_assoc]
    exact neg_eq_iff_add_eq_zero.mpr t
  rw [transpose_mul,transpose_mul,j,s,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_neg,neg_neg,Matrix.mul_assoc]
  apply twice h
  calc
    _ = ((S*(Aᵀ*J*diff d A))ᵀ).trace := (trace_transpose _).symm
    _ = _ := by rw [transpose_mul,s,e,Matrix.mul_neg,trace_neg,trace_mul_comm]

theorem Stationary.envelope (x : Stationary J U E A B S T)
    (h : a*2=1) (j : Jᵀ = -J) {d : R →+ R} (u : Leib d) (q : diff d J=0) :
    ((U-A*Bᵀ)ᵀ*diff d (A*Bᵀ)).trace=0 := by
  let W := U-A*Bᵀ
  have b : ((W*B)ᵀ*diff d A).trace=0 :=
    x.first.symm ▸ orth_variation h j u q x.isoA x.skewS
  have c : ((Wᵀ*A)ᵀ*diff d B).trace=0 :=
    x.second.symm ▸ orth_variation h j u q x.isoB x.skewT
  change (Wᵀ*_).trace=0
  rw [dmul u,dtr,Matrix.mul_add,trace_add]
  have l : (Wᵀ*(diff d A*Bᵀ)).trace=0 := by
    rw [← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,← transpose_mul,b]
  have r : (Wᵀ*(A*(diff d B)ᵀ)).trace=0 := by
    rw [← Matrix.mul_assoc,trace_mul_comm,← trace_transpose,transpose_mul,transpose_transpose,c]
  rw [l,r,zero_add]

theorem reciprocity {Z : Mat m R} {d n : R →+ R} (u : Leib d) (v : Leib n)
    (comm : ∀ x, d (n x)=n (d x)) (fixed : diff n U=0)
    (p : ((U-Z)ᵀ*diff d Z).trace=0) (q : ((U-Z)ᵀ*diff n Z).trace=0) :
    ((diff d U)ᵀ*diff n Z).trace=0 := by
  have b : diff d (diff n Z)=diff n (diff d Z) := Matrix.ext fun i j => comm _
  have g := congrArg d q
  have k := congrArg n p
  rw [dtrace,dmul u,dtr,dsub,b,transpose_sub,Matrix.sub_mul,trace_add,trace_sub,map_zero] at g
  rw [dtrace,dmul v,dtr,dsub,fixed,zero_sub,transpose_neg,Matrix.neg_mul,
    trace_add,trace_neg,map_zero] at k
  rw [← trace_transpose ((diff n Z)ᵀ*diff d Z),transpose_mul,transpose_transpose] at k
  linear_combination g - k

theorem fix_multiplier {W : Mat m R} {D : Tall m r R} {n : R →+ R}
    (v : Leib n) (j : J*J = -1) (l : Dᵀ*A=1)
    (e : W*B=J*A*S) (w : diff n W=0) (p : diff n J=0)
    (b : diff n B=0) (c : diff n A=0) : diff n S=0 := by
  have t := congrArg (diff n) e
  rw [dmul v,dmul v,dmul v,w,b,p,c,Matrix.zero_mul,Matrix.mul_zero,zero_add,Matrix.zero_mul,
    Matrix.mul_zero,zero_add,Matrix.zero_mul,zero_add] at t
  have g := congrArg (fun M => Dᵀ*(J*M)) t
  rw [Matrix.mul_zero,Matrix.mul_zero,← Matrix.mul_assoc J,← Matrix.mul_assoc J,j,
    Matrix.neg_mul,Matrix.one_mul,Matrix.neg_mul,Matrix.mul_neg,← Matrix.mul_assoc,l,
    Matrix.one_mul,eq_comm,neg_eq_zero] at g
  exact g

theorem Stationary.fixed_args (x : Stationary J U E A B S T) {n : R →+ R}
    (v : Leib n) (j : J*J = -1) (q : diff n J=0) (i : diff n E=0)
    (u : diff n U=0) (z : diff n (A*Bᵀ)=0) :
    diff n (Bᵀ*B+S)=0 ∧ diff n (Aᵀ*A+T)=0 := by
  have b : diff n B=0 := by
    have t : (A*Bᵀ)ᵀ*E=B := by
      have k := congrArg Matrix.transpose x.norm
      rw [transpose_mul,transpose_transpose,transpose_one] at k
      rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,k,Matrix.mul_one]
    conv => lhs; rw [← t]
    rw [dmul v,dtr,i,z,transpose_zero,Matrix.zero_mul,Matrix.mul_zero,add_zero]
  have c : diff n A=0 := by
    rw [dmul v,dtr,b,transpose_zero,Matrix.mul_zero,add_zero] at z
    have t := congrArg (fun M => M*E*(Bᵀ*E)⁻¹) z
    rw [Matrix.mul_assoc (diff n A) Bᵀ,Matrix.mul_assoc,mul_nonsing_inv _ x.reg,
      Matrix.mul_one,Matrix.zero_mul,Matrix.zero_mul] at t
    exact t
  have w : diff n (U-A*Bᵀ)=0 := by rw [dsub,u,z,sub_zero]
  have s := fix_multiplier v j x.norm x.first w q b c
  have left : ((E*(Bᵀ*E)⁻¹)ᵀ)*B=1 := by
    have t : Bᵀ*(E*(Bᵀ*E)⁻¹)=1 := by rw [← Matrix.mul_assoc,mul_nonsing_inv _ x.reg]
    simpa only [transpose_mul,transpose_transpose,transpose_one] using congrArg Matrix.transpose t
  have t := fix_multiplier v j left x.second (by rw [dtr,w,transpose_zero]) q c b
  have add (X Y : Sq r R) : diff n (X+Y) = diff n X + diff n Y := Matrix.map_add _ (map_add n) _ _
  simp only [add,dmul v,dtr,b,c,s,t,transpose_zero,Matrix.zero_mul,Matrix.mul_zero,add_zero,true_and]

end SP03.Series.Gauge
end

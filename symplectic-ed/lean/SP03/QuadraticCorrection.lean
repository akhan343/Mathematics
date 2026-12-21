module
public import SP03.IsotropicInverse

/-! Extending an arbitrary solution of the transverse linear problem.
The normal vector only needs a quadratic correction. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m : ℕ} {H T K P Q V R S : ComplexMat m}

structure TransverseSolution (P Q V T : ComplexMat m) : Prop where
  left : Q*T=T
  right : T*P=T
  gram : sharp T*T=P
  reverse : T*sharp T=Q
  normal : sharp T*compress P Q V=sharp (compress P Q V)*T

theorem TransverseSolution.bridge (u : TransverseSolution P Q V T)
    (j : DualPair H K) (p : complement H K=P) (q : complement (sharp H) (sharp K)=Q) :
    Bridge H T K (1-P) := by
  have w := j.adj.cut
  have k := j.adj.other
  rw [q] at w k
  refine ⟨j.iso,j.alt,by rw [sub_sub_cancel,u.gram],?_,?_,?_⟩
  · rw [← u.left,← Matrix.mul_assoc,w.zero,zero_mul]
  · have d : Q*K=0 := by simpa only [sharp_mul,w.self,sharp_sharp,sharp_zero] using congrArg sharp k
    rw [← u.left,sharp_mul,w.self,Matrix.mul_assoc,d,mul_zero]
  · rw [← p,complement,sub_sub_cancel]

theorem TransverseSolution.self (u : TransverseSolution P Q V T)
    (s : sharp P=P) (r : sharp Q=Q) :
    sharp (sharp T*V*P)=sharp T*V*P := by
  have l : sharp T*Q=sharp T := by simpa only [sharp_mul,r] using congrArg sharp u.left
  have n := u.normal
  rw [compress,sharp_mul,sharp_mul,s,r,Matrix.mul_assoc,Matrix.mul_assoc,
    ← Matrix.mul_assoc (sharp T),l,Matrix.mul_assoc,u.left] at n
  rw [sharp_mul,sharp_mul,sharp_sharp,s,Matrix.mul_assoc]
  simpa only [Matrix.mul_assoc] using n.symm

structure Correction {L : Type} [Field L] (H T K V R S : Mat m L) : Prop where
  a : sharp (sharp H*V)=sharp H*V
  b : sharp (sharp T*V+sharp H*R)=sharp T*V+sharp H*R
  c : sharp (sharp K*V+sharp T*R+sharp H*S)=sharp K*V+sharp T*R+sharp H*S
  d : sharp K*R=0
  e : sharp T*S=0
  f : sharp K*S=0

theorem correction (u : TransverseSolution P Q V T) (n : Normal H V)
    (j : DualPair H K) (p : complement H K=P) (q : complement (sharp H) (sharp K)=Q) :
    Correction H T K V (T*sharp V*K + K*sharp V*T) (K*sharp V*K) := by
  have b := u.bridge j p q
  have s := j.cut.self
  have g := j.adj.cut.self
  rw [p] at s
  rw [q] at g
  have l := u.self s g
  have th : sharp T*H=0 := by simpa using congrArg sharp b.ht
  have kt : sharp K*T=0 := by simpa using congrArg sharp b.tk
  have x : sharp T*V*(sharp H*K)=0 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc V,n.right,← Matrix.mul_assoc,← Matrix.mul_assoc,
      th,zero_mul,zero_mul]
  have y : sharp T*V=sharp T*V*P + sharp T*V*sharp K*H := by
    rw [← p,complement,Matrix.mul_sub,mul_one,Matrix.mul_add,x,zero_add,
      ← Matrix.mul_assoc _ (sharp K),sub_add_cancel]
  constructor
  · rw [sharp_mul,sharp_sharp,n.left]
  · have v : sharp H*(T*sharp V*K+K*sharp V*T) = sharp (sharp T*V*sharp K*H) := by
      rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,b.ht,zero_mul,zero_mul,zero_add]
      simp only [sharp_mul,sharp_sharp,Matrix.mul_assoc]
    rw [y,v,sharp_add,sharp_add,l,sharp_sharp]
    abel
  · have v : sharp T*(T*sharp V*K+K*sharp V*T) + sharp H*(K*sharp V*K) =
        sharp V*K - sharp K*H*sharp V*K := by
      rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,u.gram,
        ← Matrix.mul_assoc (sharp T),← Matrix.mul_assoc (sharp T),b.tk,zero_mul,zero_mul,
        add_zero,← p,complement,Matrix.sub_mul,Matrix.sub_mul,one_mul,Matrix.add_mul,
        Matrix.add_mul]
      simp only [Matrix.mul_assoc]
      abel
    have w : sharp (sharp K*H*sharp V*K) = sharp K*H*sharp V*K := by
      simp only [sharp_mul,sharp_sharp,Matrix.mul_assoc,n.right]
    rw [add_assoc,v,sharp_add,sharp_sub,w,sharp_mul,sharp_mul,sharp_sharp,sharp_sharp]
    abel
  · simp only [Matrix.mul_add,← Matrix.mul_assoc,kt,j.alt,zero_mul,add_zero]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,b.tk,zero_mul,zero_mul]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,j.alt,zero_mul,zero_mul]

theorem Correction.map {L : Type} [Field L] (c : Correction H T K V R S) (f : ℂ →+* L) :
    Correction (f.mapMatrix H) (f.mapMatrix T) (f.mapMatrix K)
      (f.mapMatrix V) (f.mapMatrix R) (f.mapMatrix S) := by
  constructor
  · simpa only [map_sharp,map_mul] using congrArg f.mapMatrix c.a
  · simpa only [map_sharp,map_mul,map_add] using congrArg f.mapMatrix c.b
  · simpa only [map_sharp,map_mul,map_add] using congrArg f.mapMatrix c.c
  · simpa only [map_sharp,map_mul,map_zero] using congrArg f.mapMatrix c.d
  · simpa only [map_sharp,map_mul,map_zero] using congrArg f.mapMatrix c.e
  · simpa only [map_sharp,map_mul,map_zero] using congrArg f.mapMatrix c.f

theorem Correction.solve {L : Type} [Field L] [CharZero L] {H T K P V R S : Mat m L}
    (c : Correction H T K V R S) (b : Bridge H T K P) (s : L) (nz : s ≠ 0) :
    ∃ X : Mat m L, linearCrit (V+s • (R+s • S)) X ∧
      s • X = flipJ H + s • (flipJ T+s • flipJ K) := by
  have w := b.symplectic s nz
  refine ⟨_,linear_of_self nz w ?_,?_⟩
  · let A := s • (s⁻¹ • H + T + s • K)
    let B := V+s • (R+s • S)
    have e : sharp A * B = sharp H*V + s • ((sharp T*V+sharp H*R) +
        s • (sharp K*V+sharp T*R+sharp H*S)) := by
      simp only [A,B,smul_add,smul_inv_smul₀ nz,sharp_add,sharp_smul,Matrix.add_mul,Matrix.mul_add,
        Matrix.smul_mul,Matrix.mul_smul,c.d,c.e,c.f,smul_zero]
      abel
    have l : sharp (sharp A*B)=sharp A*B := by
      rw [e,sharp_add,sharp_smul,sharp_add,sharp_smul,c.a,c.b,c.c]
    rw [sharp_mul,sharp_sharp] at l
    exact l.symm
  · rw [flip_add,flip_add,flip_smul,flip_smul,smul_add,smul_add,smul_inv_smul₀ nz,smul_add,
      add_assoc]

end SP03.Series
end

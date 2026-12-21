module
public import SP03.Unramified

/-! A reflexive generalized inverse with isotropic image and coimage. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m : ℕ} {L : Type} [Field L] {H C K : Mat m L}

theorem isotropic_projection [CharZero L] (z : sharp H*H=0) (e : H*C*H=H) :
    ∃ G, G*H=H ∧ H*C*G=G ∧ G*sharp G=0 ∧ G*G=G := by
  let A := H*C
  let b := (2:L)⁻¹
  have ah : A*H=H := e
  have aa : A*A=A := by unfold A; rw [← Matrix.mul_assoc,e]
  have ha : sharp A*H=0 := by unfold A; rw [sharp_mul,Matrix.mul_assoc,z,mul_zero]
  have za : sharp A*A=0 := by
    change sharp A*(H*C)=0
    rw [← Matrix.mul_assoc,ha,zero_mul]
  have bb : b+b=1 := by unfold b; norm_num
  let G := A-b • (A*sharp A)
  have gh : G*H=H := by
    unfold G
    rw [Matrix.sub_mul,ah,Matrix.smul_mul,Matrix.mul_assoc,ha,mul_zero,smul_zero,sub_zero]
  have ag : A*G=G := by
    unfold G
    rw [Matrix.mul_sub,aa,Matrix.mul_smul,← Matrix.mul_assoc,aa]
  have ga : G*A=A := by
    unfold G
    rw [Matrix.sub_mul,aa,Matrix.smul_mul,Matrix.mul_assoc,za,mul_zero,smul_zero,sub_zero]
  have gg : G*G=G := by
    calc
      G*G=G*(A*G) := by rw [ag]
      _ = G := by rw [← Matrix.mul_assoc,ga,ag]
  refine ⟨G,gh,ag,?_,gg⟩
  have sa : sharp A*sharp A=sharp A := by rw [← sharp_mul,aa]
  have gs : G*sharp A=A*sharp A-b • (A*sharp A) := by
    unfold G
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc A (sharp A) (sharp A),sa]
  have sg : sharp G=sharp A-b • (A*sharp A) := by unfold G; rw [sharp_sub,sharp_smul,sharp_mul A (sharp A),sharp_sharp]
  rw [sg,Matrix.mul_sub,gs,Matrix.mul_smul,← Matrix.mul_assoc,ga,sub_sub,← add_smul,bb,one_smul,sub_self]

structure DualPair {L : Type} [Field L] (H K : Mat m L) : Prop where
  iso : sharp H*H=0
  rev : H*sharp H=0
  alt : sharp K*K=0
  back : K*sharp K=0
  right : H*sharp K*H=H
  left : K*sharp H*K=K

theorem dual_pair [CharZero L] (z : sharp H*H=0) (w : H*sharp H=0) : ∃ K, DualPair H K := by
  obtain ⟨C,e⟩ := inner_inverse H
  obtain ⟨G,gh,ag,a,gg⟩ := isotropic_projection z e
  have t : sharp H*sharp C*sharp H=sharp H := by
    simpa only [sharp_mul,Matrix.mul_assoc] using congrArg sharp e
  obtain ⟨D,dh,_,b,_⟩ := isotropic_projection (by rw [sharp_sharp,w]) t
  have hd : H*sharp D=H := by simpa only [sharp_mul,sharp_sharp] using congrArg sharp dh
  let K := sharp G*sharp C*D
  have hk : H*sharp K=G := by
    rw [show K = _ from rfl,sharp_mul,sharp_mul,sharp_sharp,sharp_sharp,
      ← Matrix.mul_assoc,hd,← Matrix.mul_assoc,ag]
  have kh : K*sharp H=sharp G := by simpa only [sharp_mul,sharp_sharp] using congrArg sharp hk
  refine ⟨K,z,w,?_,?_,by rw [hk,gh],?_⟩
  · simp only [K,sharp_mul,sharp_sharp,Matrix.mul_assoc,← Matrix.mul_assoc G (sharp G),
      a,zero_mul,mul_zero]
  · simp only [K,sharp_mul,sharp_sharp,Matrix.mul_assoc,← Matrix.mul_assoc D (sharp D),
      b,zero_mul,mul_zero]
  · rw [kh,show K = _ from rfl,← Matrix.mul_assoc,← Matrix.mul_assoc,← sharp_mul,gg]

theorem DualPair.adj (j : DualPair H K) : DualPair (sharp H) (sharp K) := by
  refine ⟨by simpa using j.rev,by simpa using j.iso,by simpa using j.back,by simpa using j.alt,?_,?_⟩
  · simpa only [sharp_mul,sharp_sharp,Matrix.mul_assoc] using congrArg sharp j.right
  · simpa only [sharp_mul,sharp_sharp,Matrix.mul_assoc] using congrArg sharp j.left

def complement {L : Type} [Field L] (H K : Mat m L) := 1-(sharp H*K+sharp K*H)

theorem DualPair.cut {H K : ComplexMat m} (j : DualPair H K) : Cut H (complement H K) := by
  have e := cut_of_inverse j.iso j.rev j.right
  rw [sharp_sub,sharp_one,sharp_mul,sharp_sharp,Matrix.sub_mul,one_mul,Matrix.mul_sub,mul_one,
    Matrix.mul_assoc,← Matrix.mul_assoc K,j.back,zero_mul,mul_zero,sub_zero] at e
  rwa [complement,add_comm,← sub_sub]

theorem DualPair.other (j : DualPair H K) : K*complement H K=0 := by
  rw [complement,Matrix.mul_sub,mul_one,Matrix.mul_add,← Matrix.mul_assoc,j.left,
    ← Matrix.mul_assoc,j.back,zero_mul,add_zero,sub_self]

end SP03.Series
end

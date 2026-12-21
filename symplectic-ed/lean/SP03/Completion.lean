module
public import SP03.PartialIsometry

/-! Completing the zero plane by a pair of isotropic rank-one maps. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m : ℕ} {R V Z B H T P K : ComplexMat m} {d : Fin m → ℂ}

theorem Partial.hb (a : Partial V H B T P) : H * B = 0 :=
  by rw [← a.hp,Matrix.mul_assoc,a.pb,mul_zero]
theorem Partial.kb (a : Partial V H B T P) (p : K*P = K) : K * B = 0 :=
  by rw [← p,Matrix.mul_assoc,a.pb,mul_zero]

theorem complete_pair (s : Frame V R d) (b : IsRoot V B) (a : Partial V (flipJ Z) B T P)
    (v : V*Zᵀ=0) (l : Z.rank=1) (kp : K * P = K) (hk : flipJ Z * sharp K * flipJ Z = flipJ Z) :
    sharp (flipJ Z)*K + sharp K*flipJ Z = P := by
  let H := flipJ Z
  let D := sharp H*K + sharp K*H - P
  have zero : D = 0 := by
    have h : H*sharp H = 0 := by
      simpa using small_alt (A:=sharp H) (by rw [rank_sharp]; exact (small_flip l).le)
    have sd : sharp D = D := by
      simp [D,a.selfP,add_comm]
    have db : D*B = 0 := by
      rw [show D = _ from rfl,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,
        a.kb kp,show H*B=0 from a.hb,a.pb,mul_zero,mul_zero,add_zero,sub_zero]
    have bd : B*D = 0 := by simpa [sd,sharp_self.mp b.1] using congrArg sharp db
    have hd : H*D = 0 := by
      rw [show D = _ from rfl,Matrix.mul_sub,Matrix.mul_add,← Matrix.mul_assoc,h,zero_mul,
        zero_add,← Matrix.mul_assoc,show H*sharp K*H = H from hk,show H*P = H from a.hp,sub_self]
    have z : Z * std m ℂ * D = 0 := by
      have t := congrArg (fun M => -(std m ℂ * M)) hd
      simpa [H,flipJ,← Matrix.mul_assoc] using t
    exact s.rigid v (by intro e; simp [e] at l) b (sharp_self.mpr sd)
      (by rw [db,bd,add_zero]) z
  exact sub_eq_zero.mp zero

structure Bridge {L : Type} [Field L] (H T K P : Mat m L) : Prop where
  hh : sharp H * H = 0
  kk : sharp K * K = 0
  tt : sharp T * T = 1-P
  ht : sharp H * T = 0
  tk : sharp T * K = 0
  hk : sharp H * K + sharp K * H = P

theorem Bridge.symplectic {L : Type} [Field L] {H T K P : Mat m L}
    (a : Bridge H T K P) (x : L) (h : x ≠ 0) :
    Sp (x⁻¹ • H + T + x • K) := by
  have th : sharp T * H = 0 := by simpa using congrArg sharp a.ht
  have kt : sharp K * T = 0 := by simpa using congrArg sharp a.tk
  rw [sharp_sp]
  simp only [sharp_add,sharp_smul,Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,
    a.hh,a.kk,a.tt,a.ht,a.tk,th,kt,smul_zero,add_zero,zero_add,smul_smul,
    inv_mul_cancel₀ h,mul_inv_cancel₀ h,one_smul]
  rw [← a.hk]
  abel

theorem residual_scalar (u : Partial V H B T P) (a : Bridge H T K P)
    (sb : sharp B = B) (kp : K*P=K) (vh : V*sharp H=0) (hv : sharp H*V=0)
    (l : H.rank = 1) (rk : K.rank ≤ 1) : ∃ c : ℂ, V*P = c • H := by
  have kk : K*sharp K=0 := by simpa using small_alt (A:=sharp K) (by rw [rank_sharp]; exact rk)
  have tk : T * sharp K=0 := by
    have e : P*sharp K=sharp K := by simpa [u.selfP] using congrArg sharp kp
    rw [← e,← Matrix.mul_assoc,u.tp,zero_mul]
  have bp : B*P = 0 := by simpa [sb,u.selfP] using congrArg sharp u.pb
  have z := a.symplectic 1 one_ne_zero
  simp only [inv_one,one_smul] at z
  have eq : V*P = H*sharp K*(V*P) := by
    have e := congrArg (· * (V*P)) (mul_eq_one_comm.mp (sharp_sp.mp z))
    rw [Matrix.mul_assoc,sharp_add,sharp_add,Matrix.add_mul _ (sharp K),Matrix.add_mul (sharp H),
      ← Matrix.mul_assoc (sharp H),← Matrix.mul_assoc (sharp T),hv,u.tv,bp,zero_mul,add_zero,zero_add,
      ← Matrix.mul_assoc,Matrix.add_mul,Matrix.add_mul H T,tk,kk,add_zero,add_zero,one_mul] at e
    exact e.symm
  have p : V*P=V*sharp K*H := by
    rw [← a.hk,Matrix.mul_add,← Matrix.mul_assoc,vh,zero_mul,zero_add,Matrix.mul_assoc]
  obtain ⟨c,f⟩ := rank_one_sandwich l (sharp K * (V*sharp K))
  exact ⟨c,eq.trans (by rw [p]; simpa only [Matrix.mul_assoc] using f)⟩

theorem complete_one (s : Frame V R d) (b : IsRoot V B)
    (l : Z.rank = 1) (x : Vᵀ*Z=0) (y : V*Zᵀ=0) :
    ∃ (T K P : ComplexMat m) (c : ℂ), Partial V (flipJ Z) B T P ∧
      Bridge (flipJ Z) T K P ∧ K*P=K ∧ V*P=c • flipJ Z := by
  have v : V * sharp (flipJ Z) = 0 := by rw [sharp_flip,mul_neg,y,neg_zero]
  have h : sharp V * flipJ Z = 0 := by
    simp [sharp,flipJ,Matrix.mul_assoc,← Matrix.mul_assoc (std m ℂ) (std m ℂ),
      ← Matrix.mul_assoc Vᵀ Z,x]
  have k : flipJ Z * sharp V = 0 := by simpa only [sharp_mul,sharp_sharp,sharp_zero] using congrArg sharp v
  obtain ⟨T,P,u⟩ := build_partial s b h k
  obtain ⟨K,kp,tk,kk,hk⟩ := u.partner (small_flip l)
  have a : Bridge (flipJ Z) T K P :=
    ⟨small_alt (small_flip l).le,small_alt kk,u.tt,by simpa using congrArg sharp u.th,tk,
      complete_pair s b u y l kp hk⟩
  obtain ⟨c,e⟩ := residual_scalar u a (sharp_self.mp b.1) kp v
    (by simpa using congrArg sharp h) (small_flip l) kk
  exact ⟨T,K,P,c,u,a,kp,e⟩

end SP03.Series
end

module
public import SP03.Completion

/-! An exact Laurent solution for a quadratic perturbation of the data. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m : ℕ} {L : Type} [Field L] {V Z B H T P K W : Mat m L}

theorem linear_back [CharZero L] (w : Sp W) (b : sharp B = B) :
    linearCrit (W*B) (flipJ W) ∧ Pencil.Z (std m L) (W*B) (flipJ W) = B := by
  have k : skew (std m L * B) := by
    rw [skew,transpose_mul,std_transpose,mul_neg,show Bᵀ * std m L = _ from sharp_self.mpr b]
  have e : W*B = std m L * flipJ W * (std m L * B) := by
    simp [flipJ,Matrix.mul_assoc,← Matrix.mul_assoc (std m L) (std m L)]
  have x := sp_flip w
  have d := multiplier_extract x (congrArg (flipJ W + ·) e) k
  rw [residual,add_sub_cancel_left] at d
  refine ⟨linear_normal.mpr ⟨x,_,⟨k,e⟩,?_⟩,?_⟩
  · rintro S ⟨s,f⟩
    have h := multiplier_extract x (congrArg (flipJ W + ·) f) s
    rw [residual,add_sub_cancel_left,d] at h
    exact neg_injective h.symm
  · rw [Pencil.Z,d,mul_neg,← Matrix.mul_assoc,std_square,neg_mul,one_mul,neg_neg]

def trial (s : L) (Z T K : Mat m L) := s⁻¹ • flipJ Z + T + s • K

theorem scaled_trial (s : L) (n : s ≠ 0) (Z T K : Mat m L) :
    s • flipJ (trial s Z T K) = Z + s • (flipJ T + s • flipJ K) := by
  simp only [trial,flip_add,flip_smul,flip_flip,smul_add,smul_inv_smul₀ n,add_assoc]

theorem trial_product (s c : L) (n : s ≠ 0)
    (hb : flipJ Z * B = 0) (hp : flipJ Z * P = flipJ Z)
    (tb : T*B = V - c • flipJ Z) (tp : T*P=0)
    (kb : K*B=0) (kp : K*P=K) :
    trial s Z T K * (B + s • (c • P)) = V + s • (s • (c • K)) := by
  simp only [trial,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    hb,hp,tb,tp,kb,kp,smul_zero,smul_add]
  rw [smul_comm s c (s⁻¹ • flipJ Z),smul_inv_smul₀ n,smul_comm c s K]
  abel

theorem map_sharp (f : ℂ →+* L) (A : ComplexMat m) :
    f.mapMatrix (sharp A) = sharp (f.mapMatrix A) := by
  have j : f.mapMatrix (std m ℂ) = std m L := by
    rw [std_blocks,std_blocks]
    ext i k
    rcases i with i|i <;> rcases k with k|k <;>
      simp [Matrix.one_apply,apply_ite f]
  rw [sharp,map_neg,map_mul,map_mul,j]; rfl

theorem map_flip (f : ℂ →+* L) (A : ComplexMat m) :
    f.mapMatrix (flipJ A) = flipJ (f.mapMatrix A) := by
  have j : f.mapMatrix (std m ℂ) = std m L := by
    rw [std_blocks,std_blocks]
    ext i k
    rcases i with i|i <;> rcases k with k|k <;>
      simp [Matrix.one_apply,apply_ite f]
  rw [flipJ,map_mul,map_mul,j]; rfl

theorem Bridge.map {H T K P : ComplexMat m} (a : Bridge H T K P) (f : ℂ →+* L) :
    Bridge (f.mapMatrix H) (f.mapMatrix T) (f.mapMatrix K) (f.mapMatrix P) := by
  constructor
  · simpa only [map_sharp,map_mul,map_zero] using congrArg f.mapMatrix a.hh
  · simpa only [map_sharp,map_mul,map_zero] using congrArg f.mapMatrix a.kk
  · simpa only [map_sharp,map_mul,map_sub,map_one] using congrArg f.mapMatrix a.tt
  · simpa only [map_sharp,map_mul,map_zero] using congrArg f.mapMatrix a.ht
  · simpa only [map_sharp,map_mul,map_zero] using congrArg f.mapMatrix a.tk
  · simpa only [map_sharp,map_mul,map_add] using congrArg f.mapMatrix a.hk

theorem mapped_trial {V Z B T P K : ComplexMat m} {c : ℂ}
    (f : ℂ →+* L) (s : L) (n : s ≠ 0)
    (a : Partial V (flipJ Z) B T P) (b : Bridge (flipJ Z) T K P)
    (kp : K*P=K) (g : V*P=c • flipJ Z) (sb : sharp B=B) :
    let W := trial s (f.mapMatrix Z) (f.mapMatrix T) (f.mapMatrix K)
    let D := f.mapMatrix B + s • f.mapMatrix (c • P)
    Sp W ∧ sharp D = D ∧
    s • flipJ W + W*D =
      f.mapMatrix (Z+V) + s • (f.mapMatrix (flipJ T) + s • f.mapMatrix (flipJ K+c • K)) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · simpa only [map_flip,trial] using (b.map f).symplectic s n
  · rw [sharp_add,sharp_smul,← map_sharp,← map_sharp,sb,sharp_smul,a.selfP]
  · rw [scaled_trial s n,Pencil.map_s,trial_product (V:=f.mapMatrix V) s (f c) n]
    · simp only [map_add,map_flip,Pencil.map_s,smul_add]
      abel
    · simpa only [map_flip,map_mul,map_zero] using congrArg f.mapMatrix a.hb
    · simpa only [map_flip,map_mul] using congrArg f.mapMatrix a.hp
    · simpa only [g,map_flip,Pencil.map_s,map_mul,map_sub] using congrArg f.mapMatrix a.tb
    · simpa only [map_mul,map_zero] using congrArg f.mapMatrix a.tp
    · simpa only [map_mul,map_zero] using congrArg f.mapMatrix (a.kb kp)
    · simpa only [map_mul] using congrArg f.mapMatrix kp

end SP03.Series
end

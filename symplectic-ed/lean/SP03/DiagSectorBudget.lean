module
public import SP03.DiagSectorHermite

/-! Conditional numerical consequences of the four orbit-packet bounds. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit.Diagonal
open Matrix Matching Census PrimeLift PrimeFiber Module
variable {d : I₄ → ℂ} {n : ℕ}

open Census32

/-- These four lower bounds are separate inputs, from the external orbit computations. -/
def PacketBounds (d : I₄ → ℂ) : Prop := 8 ≤ U d ∧ 27 ≤ V d ∧ 20 ≤ W d ∧ 311 ≤ Census32.Z d

theorem packet_lower (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d))
    (a : PacketBounds d) : 747 + defect d ≤ finrank ℂ (mirrorMinus d) := by
  rw [character_count v f,Census32.units]
  obtain ⟨_,_,_,_⟩ := a
  omega

theorem packet_budget (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d))
    (a : PacketBounds d) : GenericCount 4 31392 ↔
    32*(16*(U d-8)+8*(V d-27)+4*(W d-20)+(Census32.Z d-311)+defect d)+loss d=512 := by
  rw [generic v f,Census32.units]
  obtain ⟨_,_,_,_⟩ := a
  omega

theorem reduced_iff (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d)) :
    defect d=0 ↔ IsReduced (A d) := by
  constructor
  · intro h
    have z := exponent v f (by decide : 1>0) (by omega)
    rw [pow_one] at z
    constructor
    intro x n
    have t := mem_nilradical.mpr n
    rw [z] at t
    exact t
  intro h
  have a : layer d 1=⊥ := by
    apply eq_bot_iff.mpr
    rw [layer,pow_one]
    exact fun _ k => (mem_nilradical.mp k).eq_zero
  have b := first_order f
  rw [a,finrank_bot,singular_card v f] at b
  have c := layer_length v f (by decide : (1:ℕ)≠0)
  rw [a,finrank_bot] at c
  omega

theorem sharp (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d))
    (a : PacketBounds d) (l : 512 ≤ loss d) :
    GenericCount 4 31392 ↔ loss d=512 ∧ finrank ℂ (mirrorMinus d)=747 ∧
       U d=8 ∧ V d=27 ∧ W d=20 ∧ Census32.Z d=311 ∧ IsReduced (A d) := by
  have e := character_count v f
  rw [Census32.units] at e
  rw [packet_budget v f a,← reduced_iff v f]
  obtain ⟨_,_,_,_⟩ := a
  omega

theorem positive_loss (v : AlgebraicIndependent ℚ d) (f : Finite (Fiber d))
    (a : PacketBounds d) (l : 0 < loss d) (g : GenericCount 4 31392) :
    (747 + defect d ≤ finrank ℂ (mirrorMinus d) ∧ finrank ℂ (mirrorMinus d) ≤ 762) ∧
    U d=8 ∧ V d ≤ 28 ∧ W d ≤ 23 ∧ Census32.Z d ≤ 326 ∧
    defect d ≤ 15 ∧ Nat.card (Singular d) ≤ 224 ∧
    (nilradical (A d))^15=0 ∧ ∃ t : ℕ, 1 ≤ t ∧ t ≤ 16 ∧ loss d = 32*t := by
  have u := no_equality v l g
  have b := packet_lower v f a
  have k := singular_bound v f
  have w := singular_card v f
  have e := (packet_budget v f a).mp g
  have z := exponent v f (by decide : 15>0) (by omega)
  have q : ∃ t : ℕ, 1 ≤ t ∧ t ≤ 16 ∧ loss d = 32*t :=
    ⟨loss d / 32,by omega⟩
  obtain ⟨_,_,_,_⟩ := a
  exact ⟨⟨b,by omega⟩,by omega,by omega,by omega,by omega,by omega,by omega,z,q⟩

end SP03.Triple.FourSplit.Diagonal
end

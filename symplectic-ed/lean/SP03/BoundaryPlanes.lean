module
public import SP03.Orbit
public import SP03.Macaulay

/-! Doubly isotropic planes in dimension four and the action of the
infinitesimal isometries on them. No conjugate transpose occurs. -/
@[expose] public section
noncomputable section
namespace SP03.Boundary
open Complex Matrix

def e (t : ℂ) : Bool → Vec 2
  | true => Sum.elim ![1,t] ![I,I*t]
  | false => Sum.elim ![-t,1] ![I*t,-I]

def de : Bool → Vec 2
  | true => Sum.elim ![0,1] ![0,I]
  | false => Sum.elim ![-1,0] ![I,0]

theorem e_zero (t : ℂ) (i j : Bool) : e t i ⬝ᵥ e t j = 0 := by
  cases i <;> cases j <;>
    simp [e,dotProduct,Fin.sum_univ_two] <;> ring_nf <;> simp [I_sq]

theorem je (t : ℂ) (i : Bool) :
    std 2 ℂ *ᵥ e t i = (if i then I else -I) • e t i := by
  funext j
  cases i <;> rcases j with j|j <;> fin_cases j <;>
    simp [std_blocks,mulVec,dotProduct,e,Matrix.one_apply] <;>
    ring_nf <;> simp [I_sq]

theorem e_alt (t : ℂ) (i j : Bool) : form (e t i) (e t j) = 0 := by
  rw [form,je,dotProduct_smul,e_zero,smul_zero]

def genTop (B : OrbitBlock 2) := (B-Bᵀ) + I • (B+Bᵀ)
def alpha (B : OrbitBlock 2) (t : ℂ) (i : Bool) :=
  (if i then genTop B 0 0 else -genTop B 1 1) + genTop B 0 1 * t
def beta (B : OrbitBlock 2) (t : ℂ) :=
  genTop B 1 0 + (genTop B 1 1 - genTop B 0 0)*t - genTop B 0 1*t^2

set_option maxHeartbeats 2000000 in
theorem gen_e (B : OrbitBlock 2) (t : ℂ) (i : Bool) :
    generator B *ᵥ e t i = alpha B t i • e t i + beta B t • de i := by
  funext k
  cases i <;> rcases k with k|k <;> fin_cases k <;>
    simp [e,de,generator,alpha,beta,genTop,mulVec,dotProduct,Fin.sum_univ_two] <;>
    ring_nf <;> simp [I_sq] <;> ring

abbrev Param := ℂ × ℂ
abbrev Pair := Bool × Bool
def tile (p : Param) (a : Pair) := vecMulVec (e p.1 a.1) (e p.2 a.2)
def leftTile (p : Param) (a : Pair) := vecMulVec (de a.1) (e p.2 a.2)
def rightTile (p : Param) (a : Pair) := vecMulVec (e p.1 a.1) (de a.2)

theorem tile_orbit (p : Param) (a : Pair) (B : Parameters 2) :
    orbitMap (tile p a) B =
      (alpha B.1 p.1 a.1 - alpha B.2 p.2 a.2) • tile p a +
      beta B.1 p.1 • leftTile p a - beta B.2 p.2 • rightTile p a := by
  change generator B.1 * tile p a + tile p a * generator B.2 = _
  unfold tile leftTile rightTile
  rw [mul_vecMulVec,vecMulVec_mul,← mulVec_transpose,generator_skew,neg_mulVec,
    gen_e,gen_e,add_vecMulVec,smul_vecMulVec,smul_vecMulVec,
    vecMulVec_neg,vecMulVec_add,vecMulVec_smul,vecMulVec_smul,sub_smul]
  abel

def sumTiles (p : Param) (c : Pair → ℂ) := ∑ a, c a • tile p a

theorem sumTiles_isotropic (p : Param) (c : Pair → ℂ) (A : ComplexMat 2)
    (h : ∀ i j, e p.1 i ⬝ᵥ (A *ᵥ e p.1 j) = 0) :
    (sumTiles p c)ᵀ * A * sumTiles p c = 0 := by
  simp only [sumTiles,tile,transpose_sum,transpose_smul,transpose_vecMulVec,
    Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [Matrix.mul_assoc,mul_vecMulVec,vecMulVec_mul_vecMulVec,h,zero_smul]
  simp

theorem sumTiles_flip (p : Param) (c : Pair → ℂ) :
    (sumTiles p c)ᵀ = sumTiles p.swap (c ∘ Prod.swap) := by
  simp only [sumTiles,tile,transpose_sum,transpose_smul,transpose_vecMulVec]
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl

theorem sumTiles_zero (p : Param) (c : Pair → ℂ) :
    (sumTiles p c)ᵀ * sumTiles p c = 0 := by
  simpa using sumTiles_isotropic p c 1 (fun i j => by simp [e_zero])

theorem sumTiles_alt (p : Param) (c : Pair → ℂ) :
    (sumTiles p c)ᵀ * std 2 ℂ * sumTiles p c = 0 :=
  sumTiles_isotropic p c _ (e_alt _)

def AtInfinity (U Y : ComplexMat 2) :=
  Y ∈ orbitSlice U ∧ Yᵀ * std 2 ℂ * Y = 0 ∧ Y * std 2 ℂ * Yᵀ = 0 ∧
  Yᵀ * Y = 0 ∧ Y * Yᵀ = 0

theorem boundary_suffices (U : ComplexMat 2) (p : Param) (c : Pair → ℂ)
    (h : ∀ B, pairing U (orbitMap (sumTiles p c) B) = 0) :
    AtInfinity U (sumTiles p c) := by
  have e := sumTiles_flip p c
  refine ⟨?_,sumTiles_alt p c,?_,sumTiles_zero p c,?_⟩
  · apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro B
    change pairing (sumTiles p c) (orbitMap U B) = 0
    rw [pairing_flip,orbit_skew,h,neg_zero]
  · simpa only [← e,transpose_transpose] using sumTiles_alt p.swap (c ∘ Prod.swap)
  · simpa only [← e,transpose_transpose] using sumTiles_zero p.swap (c ∘ Prod.swap)
end SP03.Boundary
end

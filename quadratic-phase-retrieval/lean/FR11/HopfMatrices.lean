module
public import FR11.Basic
public import FR11.HopfFour
public import FR11.HopfTriples

/-!
# Matrix interpretation of the quaternionic construction

The rows record the three imaginary components of each doubled quadratic.
The coordinates of each quaternion are real, i, j, k in this order.
-/

@[expose] public section
noncomputable section
open scoped Quaternion
namespace FR11.Hopf

theorem cross_add (u x y z : V) : cross u (x+y) z = cross u x z + cross u y z := by
  simp only [cross,star_add,add_mul,mul_add]
  abel

theorem cross_smul_left (u x y : V) (t : ℝ) : cross u (t • x) y = t • cross u x y := by
  simp only [cross,Quaternion.star_smul,smul_mul_assoc,mul_smul_comm,smul_add]

theorem cross_comm (u x y : V) : cross u x y = cross u y x := add_comm _ _

theorem cross_re {u : V} (hu : Axis u) (x y : V) : (cross u x y).re = 0 := by
  apply Quaternion.star_eq_neg.mp
  simp [cross,star_mul,hu.imag,mul_assoc,add_comm]

def pack (a b c d : V) : Fin 12 → ℝ :=
  ![a.imI,a.imJ,a.imK,b.imI,b.imJ,b.imK,c.imI,c.imJ,c.imK,d.imI,d.imJ,d.imK]

theorem pack_add (a b c d a' b' c' d' : V) :
    pack (a+a') (b+b') (c+c') (d+d') = pack a b c d + pack a' b' c' d' := by
  funext i
  fin_cases i <;> rfl

theorem pack_smul (a b c d : V) (t : ℝ) :
    pack (t • a) (t • b) (t • c) (t • d) = t • pack a b c d := by
  funext i
  fin_cases i <;> rfl

theorem pack_zero {a b c d : V} (ha : a.re = 0) (hb : b.re = 0) (hc : c.re = 0) (hd : d.re = 0)
    (hz : pack a b c d = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 :=
  ⟨QuaternionAlgebra.ext ha (congrFun hz 0) (congrFun hz 1) (congrFun hz 2),
   QuaternionAlgebra.ext hb (congrFun hz 3) (congrFun hz 4) (congrFun hz 5),
   QuaternionAlgebra.ext hc (congrFun hz 6) (congrFun hz 7) (congrFun hz 8),
   QuaternionAlgebra.ext hd (congrFun hz 9) (congrFun hz 10) (congrFun hz 11)⟩

namespace Four

def B (x y : Space) : Fin 12 → ℝ :=
  pack (cross I x.1 y.1) (cross J x.2 y.2) (cross K (x.1+x.2) (y.1+y.2))
    (cross (-I) (x.1+p*x.2) (y.1+p*y.2))

theorem symm (x y : Space) : B x y = B y x := by
  unfold B
  rw [cross_comm I x.1, cross_comm J x.2, cross_comm K (x.1+x.2), cross_comm (-I) (x.1+p*x.2)]

theorem add (x y z : Space) : B (x+y) z = B x z + B y z := by
  simp only [B,Prod.fst_add,Prod.snd_add,mul_add]
  rw [add_add_add_comm x.1 y.1 x.2, add_add_add_comm x.1 y.1 (p*x.2)]
  simp only [cross_add,pack_add]

theorem smul (t : ℝ) (x y : Space) : B (t • x) y = t • B x y := by
  simp only [B,Prod.smul_fst,Prod.smul_snd,mul_smul_comm,← smul_add,cross_smul_left,pack_smul]

theorem regular (x y : Space) (hz : B x y = 0) : x = 0 ∨ y = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := pack_zero (cross_re i_axis x.1 y.1) (cross_re j_axis x.2 y.2)
    (cross_re k_axis (x.1+x.2) (y.1+y.2)) (cross_re neg_i_axis (x.1+p*x.2) (y.1+p*y.2)) hz
  rcases nonsingular x.1 x.2 y.1 y.2 h₁ h₂ h₃ h₄ with ⟨h,h'⟩ | ⟨h,h'⟩
  · exact Or.inl (Prod.ext h h')
  · exact Or.inr (Prod.ext h h')

variable {d : ℕ}

def family (T : (Fin d → ℝ) →ₗ[ℝ] Space) : Family ℝ d 12 :=
  matrices (fun x y => B (T x) (T y))

theorem hermitian (T : (Fin d → ℝ) →ₗ[ℝ] Space) : ∀ j, (family T j).IsHermitian :=
  matrices_hermitian (fun x y => symm (T x) (T y))

theorem retrieves (T : (Fin d → ℝ) →ₗ[ℝ] Space) (ht : Function.Injective T) :
    Retrieves (family T) := by
  apply matrices_retrieves (fun x y => symm (T x) (T y))
  · intro x y z
    rw [map_add,add]
  · intro t x y
    rw [map_smul,smul]
  · intro x y hz
    rcases regular _ _ hz with h|h
    · exact Or.inl (ht (h.trans (map_zero T).symm))
    · exact Or.inr (ht (h.trans (map_zero T).symm))

def eight : (Fin 8 → ℝ) →ₗ[ℝ] Space where
  toFun x := (⟨x 0,x 1,x 2,x 3⟩,⟨x 4,x 5,x 6,x 7⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def seven : (Fin 7 → ℝ) →ₗ[ℝ] Space where
  toFun x := (⟨x 0,x 1,x 2,x 3⟩,⟨x 4,x 5,x 6,0⟩)
  map_add' x y := by ext <;> simp
  map_smul' t x := by ext <;> simp

theorem eight_injective : Function.Injective eight := by
  intro x y h
  simp [eight, Prod.ext_iff, QuaternionAlgebra.ext_iff] at h
  funext i
  fin_cases i <;> tauto

theorem seven_injective : Function.Injective seven := by
  intro x y h
  simp [seven, Prod.ext_iff, QuaternionAlgebra.ext_iff] at h
  funext i
  fin_cases i <;> tauto

theorem eight_retrieves : Retrieves (family eight) := retrieves eight eight_injective

theorem seven_retrieves : Retrieves (family seven) := retrieves seven seven_injective

theorem eight_feasible : Feasible ℝ 8 12 := ⟨family eight,hermitian _,eight_retrieves⟩

theorem seven_feasible : Feasible ℝ 7 12 := ⟨family seven,hermitian _,seven_retrieves⟩

#print axioms retrieves
#print axioms eight_feasible
#print axioms seven_feasible

end Four
end FR11.Hopf

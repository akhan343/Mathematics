module
public import FR11.FanPairLower

/-! # Sharp count for a two-coordinate sign change in real dimension seven

Use coefficient multiplication on polynomials supported in degrees
0, 1, 2, 4, with only the degree-four coefficient constrained to be real.
The sign change is substitution of -z for z.
-/
@[expose] public section
noncomputable section
namespace FR11.Fan.PairSign
open Matrix

def a (x : Vec 7) : ℂ := ⟨x 2,x 3⟩
def b (x : Vec 7) : ℂ := ⟨x 0,x 1⟩
def c (x : Vec 7) : ℂ := ⟨x 4,x 5⟩
def d (x : Vec 7) : ℂ := (x 6 : ℂ)

theorem components {x : Vec 7} (ha : a x = 0) (hb : b x = 0) (hc : c x = 0)
    (hd : d x = 0) : x = 0 := by
  simp [a,b,c,d,Complex.ext_iff] at ha hb hc hd
  funext i; fin_cases i <;> simp_all

def prod (x y : Vec 7) : Fin 7 → ℂ :=
  ![a x*a y, b x*a y+a x*b y, c x*a y+b x*b y+a x*c y,
    c x*b y+b x*c y, d x*a y+c x*c y+a x*d y, d x*b y+b x*d y, d x*c y+c x*d y]

theorem comm (x y : Vec 7) : prod x y = prod y x := by
  funext i; fin_cases i <;> simp [prod] <;> ring

theorem add (x y z : Vec 7) : prod (x+y) z = prod x z + prod y z := by
  have ha : a (x+y) = a x + a y := rfl
  have hb : b (x+y) = b x + b y := rfl
  have hc : c (x+y) = c x + c y := rfl
  have hd : d (x+y) = d x + d y := by simp [d]
  funext i; fin_cases i <;> simp [prod,ha,hb,hc,hd] <;> ring

theorem scale (t : ℝ) (x y : Vec 7) : prod (t • x) y = t • prod x y := by
  have ha : a (t • x) = t • a x := by simp [a,Complex.ext_iff]
  have hb : b (t • x) = t • b x := by simp [b,Complex.ext_iff]
  have hc : c (t • x) = t • c x := by simp [c,Complex.ext_iff]
  have hd : d (t • x) = t • d x := by simp [d,Complex.real_smul]
  funext i; fin_cases i <;> simp [prod,ha,hb,hc,hd,Complex.real_smul] <;> ring

theorem signed (x y : Vec 7) (i : Fin 7) : prod (flip2 x) (flip2 y) i =
    if i.val % 2 = 0 then prod x y i else -prod x y i := by
  have ha (x) : a (flip2 x) = a x := rfl
  have hb (x) : b (flip2 x) = -b x := rfl
  have hc (x) : c (flip2 x) = c x := rfl
  have hd (x) : d (flip2 x) = d x := rfl
  fin_cases i <;> norm_num [prod,ha,hb,hc,hd] <;> ring

theorem right_zero {x y : Vec 7} (h : prod x y = 0) (hd : d x * d y = 0)
    (ha : a x = 0) : x = 0 ∨ y = 0 := by
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  have h₃ := congrFun h 3
  have h₄ := congrFun h 4
  have h₅ := congrFun h 5
  have h₆ := congrFun h 6
  simp [prod,ha] at h₁ h₂ h₃ h₄ h₅ h₆
  by_cases hb : b x = 0
  · by_cases hc : c x = 0
    · by_cases he : d x = 0
      · exact Or.inl (components ha hb hc he)
      · simp [hb,hc,he] at h₄ h₅ h₆ hd
        exact Or.inr (components h₄ h₅ h₆ hd)
    · simp [hb,hc] at h₂ h₃
      simp [h₂,hc] at h₄
      simp [h₄,hc] at h₆
      exact Or.inr (components h₂ h₃ h₄ h₆)
  · simp [hb] at h₁
    simp [h₁,hb] at h₂
    simp [h₂,hb] at h₃ h₅
    exact Or.inr (components h₁ h₂ h₃ h₅)

def B (x y : Vec 7) : Vec 15 :=
  Fin.cons (α := fun _ => ℝ) (x 6 * y 6) (unpair 7 (prod x y))

theorem B_comm (x y : Vec 7) : B x y = B y x := by
  unfold B
  rw [comm x y,mul_comm (x 6)]

theorem B_add (x y z : Vec 7) : B (x+y) z = B x z + B y z := by
  funext i; cases i using Fin.cases <;> simp [B,add,add_mul]

theorem B_scale (t : ℝ) (x y : Vec 7) : B (t • x) y = t • B x y := by
  funext i; cases i using Fin.cases <;> simp [B,scale,mul_assoc]

theorem regular (x y : Vec 7) (h : B x y = 0) : x = 0 ∨ y = 0 := by
  have he : x 6 * y 6 = 0 := by simpa [B] using congrFun h 0
  have hd : d x * d y = 0 := by rw [d,d,← Complex.ofReal_mul,he,Complex.ofReal_zero]
  have hp : prod x y = 0 := by
    apply unpair_inj 7
    rw [map_zero]
    funext i; simpa [B] using congrFun h i.succ
  have ha : a x * a y = 0 := congrFun hp 0
  rcases mul_eq_zero.mp ha with hx | hy
  · exact right_zero hp hd hx
  · exact Or.symm (right_zero (x := y) (y := x) (by rw [comm,hp]) (by rw [mul_comm,hd]) hy)

def mask : Vec 15 :=
  Fin.cons (α := fun _ => ℝ) 1 (fun i : Fin (2*7) =>
    if (finProdFinEquiv.symm i : Fin 2 × Fin 7).2.val % 2 = 0 then 1 else -1)

def E : Vec 15 →ₗ[ℝ] Vec 15 where
  toFun x i := mask i * x i
  map_add' x y := by funext i; exact mul_add _ _ _
  map_smul' t x := by funext i; simp; ring

theorem equivariance (x y : Vec 7) : E (B x y) = B (flip2 x) (flip2 y) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [E,B,mask,flip2]
  | succ i =>
    obtain ⟨⟨k,j⟩,rfl⟩ := (finProdFinEquiv (m := 2) (n := 7)).surjective i
    simp only [E,LinearMap.coe_mk,AddHom.coe_mk,B,mask,Fin.cons_succ,Equiv.symm_apply_apply,unpair_apply,signed]
    split_ifs <;> simp

def family : Family ℝ 7 15 := matrices B

theorem hermitian : ∀ j, (family j).IsHermitian := matrices_hermitian B_comm

theorem retrieves : Retrieves family := matrices_retrieves B_comm B_add B_scale regular

theorem sharp : IsLeast {m | pairSign m} 15 := by
  refine ⟨⟨family,hermitian,retrieves,E,?_⟩,fun _ h => lower h⟩
  have ho (x y) : outputs family x y = B x y :=
    funext fun i => matrices_apply B_comm B_add B_scale x y i
  intro x y
  rw [ho,ho,equivariance]

#print axioms odd_cross
#print axioms lower
#print axioms retrieves
#print axioms equivariance
#print axioms sharp

end FR11.Fan.PairSign

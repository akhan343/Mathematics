module
public import SP03.GeoBridgeRadical

/-! The full projective Hessian of the logarithmic numerator. Its kernel consists exactly of the motions fixing the projective tensor and preserving the residual incidence. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags.Bridge
open Matrix Gauge
variable {m r : ℕ} {U Z W : ComplexMat m} {A B : Tall m r ℂ} {K : Sq r ℂ}

variable {x y : Dir m r}

/-- Pairing with the tensor detects the radial differential. -/
def radialForm (A B : Tall m r ℂ) (K : Sq r ℂ) : Module.Dual ℂ (Dir m r) where
  toFun h := pairing (matrix A B K) (velocity A B K h)
  map_add' h g := by rw [map_add,p_add]
  map_smul' c h := by rw [map_smul,p_smul]; rfl

theorem crit_pair (p : Critical U A B K) (x : Dir m r) :
    pairing U (speed A B K x) = radialForm A B K x :=
  by
  have v := p.zero x
  rw [p_left,sub_eq_zero] at v
  exact v

/-- Product-rule derivative of logNumerator, testing against the moving
fundamental vector of generator y while varying in direction x. -/
def logDeriv (U : ComplexMat m) (A B : Tall m r ℂ) (K : Sq r ℂ) (x y : Dir m r) :=
  let Z := matrix A B K
  let D := speed A B K x
  let F := speed A B K y
  let M := second A B K x y
  pairing U D * pairing Z F + pairing U Z * (pairing D F + pairing Z M) -
  (pairing D Z + pairing Z D) * pairing U F - pairing Z Z * pairing U M

def logHess (p : Critical U A B K) : Dir m r →ₗ[ℂ] Module.Dual ℂ (Dir m r) :=
  pairing (matrix A B K) (matrix A B K) • linearize p -
  (radialForm A B K).smulRight (radialForm A B K)

theorem logHess_apply (p : Critical U A B K) (x y : Dir m r) :
    logHess p x y =
      pairing (matrix A B K) (matrix A B K)*hess U A B K x y -
      radialForm A B K x * radialForm A B K y := rfl

theorem logHess_deriv (p : Critical U A B K) (x y : Dir m r) :
    logHess p x y=logDeriv U A B K x y := by
  simp only [logHess_apply,logDeriv,hess,p_left,radial p.centre,
    crit_pair p,pairing_swap (speed A B K x) (matrix A B K)]
  change _ = _ * radialForm A B K y + _ * _ -
    (radialForm A B K x + radialForm A B K x) * _ - _
  ring

theorem logHess_symm (p : Critical U A B K) (x y : Dir m r) :
    logHess p x y=logHess p y x := by
  rw [logHess_apply,logHess_apply,hess_symm p,mul_comm (radialForm A B K x)]

theorem slot_hess (p : Critical U A B K) (y : Dir m r) :
    hess U A B K (slot K) y=radialForm A B K y := by
  rw [hess,second,speed_slot,act_slot,add_zero,central_act p.centre,sub_zero]
  rfl

def trim (K : Sq r ℂ) (x : Dir m r) (c : ℂ) : Dir m r := x - c • slot K

theorem trim_hess (p : Critical U A B K) (x y : Dir m r) (c : ℂ) :
    hess U A B K (trim K x c) y=hess U A B K x y - c * radialForm A B K y := by
  change linearize p (x - c • slot K) y = _
  rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  change _ - c*hess U A B K (slot K) y=_
  rw [slot_hess p]; rfl

theorem speed_trim (x : Dir m r) (c : ℂ) :
    speed A B K (trim K x c) = speed A B K x - c • matrix A B K := by
  change velocity A B K (x - c • slot K) = _
  rw [map_sub,map_smul]
  change _ - c • speed A B K (slot K) = _
  rw [speed_slot]; rfl

theorem inc_trim (x : Dir m r) (c : ℂ) :
    incidenceSpeed W A B (trim K x c) = incidenceSpeed W A B x := by
  simp [trim,slot,incidenceSpeed]

theorem log_kernel (a : AlgebraicIndependent ℚ (flat U)) (p : Critical U A B K)
    (n : matrix A B K≠0) (x : Dir m r) :
    x∈LinearMap.ker (logHess p) ↔
      (∃ c : ℂ, speed A B K x=c • matrix A B K) ∧ incidenceSpeed (U-matrix A B K) A B x=0 := by
  let q := pairing (matrix A B K) (matrix A B K)
  have e : q≠0 := non_null a p.centre n
  constructor
  · intro h
    let c := radialForm A B K x / q
    have k : ∀ y, hess U A B K (trim K x c) y=0 := by
      intro y
      have f : logHess p x y=0 := DFunLike.congr_fun (LinearMap.mem_ker.mp h) y
      rw [logHess_apply] at f
      rw [trim_hess p]
      change _ - radialForm A B K x / q * _ = _
      change q * _ - _ = 0 at f
      field_simp
      linear_combination f
    obtain ⟨w,v⟩ := (kernel_iff a p _).mp k
    rw [speed_trim,sub_eq_zero] at w
    rw [inc_trim] at v
    exact ⟨⟨c,w⟩,v⟩
  rintro ⟨⟨c,f⟩,v⟩
  have b : radialForm A B K x=c*q := by
    change pairing (matrix A B K) (speed A B K x)=_
    rw [f,p_smul]
  have h := (kernel_iff a p (trim K x c)).mpr
    ⟨by rw [speed_trim,f,sub_self],by rw [inc_trim,v]⟩
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro y
  have w := h y
  rw [trim_hess p,sub_eq_zero] at w
  rw [logHess_apply,b,w]
  change q*(c*_)-c*q*_=0
  ring

end SP03.Series.Flags.Bridge
end

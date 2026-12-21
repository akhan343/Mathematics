module
public import SP03.GeoBridgeMotion

/-! Hessian of the affine tensor objective, with the factor two suppressed. Commutator cancellation proves symmetry at every stationary tensor. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags.Bridge
open Matrix Gauge
variable {m r : ℕ} {U Z W : ComplexMat m} {A B : Tall m r ℂ} {K : Sq r ℂ}

def comm (h g : Dir m r) : Dir m r :=
  (⟨h.1.val*g.1.val-g.1.val*h.1.val, comm_lie h.1.property g.1.property⟩,
   ⟨h.2.1.val*g.2.1.val-g.2.1.val*h.2.1.val, comm_lie h.2.1.property g.2.1.property⟩,0)

theorem comm_action (h g : Dir m r) (Z : ComplexMat m) :
    action h (action g Z) - action g (action h Z) = action (comm h g) Z := by
  simp only [action,comm,transpose_sub,transpose_mul,Matrix.add_mul,Matrix.mul_add,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_assoc]
  abel

theorem act_add (h : Dir m r) (Z W : ComplexMat m) :
    action h (Z+W)=action h Z + action h W := by
  simp only [action,Matrix.mul_add,Matrix.add_mul]; abel

theorem act_zero (h : Dir m r) : action h 0=0 := by simp [action]
theorem act_slot (C : Sq r ℂ) (Z : ComplexMat m) : action (slot C) Z=0 := by simp [action,slot]

theorem core_add (C D : Sq r ℂ) : matrix A B (C+D)=matrix A B C + matrix A B D := by
  rw [matrix,matrix,matrix,Matrix.mul_add,Matrix.add_mul]

theorem core_smul (c : ℂ) (C : Sq r ℂ) : matrix A B (c • C)=c • matrix A B C := by
  rw [matrix,matrix,Matrix.mul_smul,Matrix.smul_mul]

theorem add_act (h g : Dir m r) (Z : ComplexMat m) :
    action (h+g) Z=action h Z+action g Z := by
  simp only [action,Prod.fst_add,Prod.snd_add,Submodule.coe_add,transpose_add,
    Matrix.add_mul,Matrix.mul_add]
  abel

theorem smul_act (c : ℂ) (h : Dir m r) (Z : ComplexMat m) :
    action (c • h) Z=c • action h Z := by
  simp [action,smul_add]

theorem act_smul (c : ℂ) (h : Dir m r) (Z : ComplexMat m) :
    action h (c • Z)=c • action h Z := by
  simp [action,smul_add]

def velocity (A B : Tall m r ℂ) (K : Sq r ℂ) : Dir m r →ₗ[ℂ] ComplexMat m where
  toFun := speed A B K
  map_add' h g := by
    change action (h+g) _ + matrix A B (h.2.2+g.2.2)=_
    rw [add_act,core_add,speed,speed]; abel
  map_smul' c h := by
    change action (c • h) _ + matrix A B (c • h.2.2)=c • speed A B K h
    rw [smul_act,core_smul,speed,smul_add]

def second (A B : Tall m r ℂ) (K : Sq r ℂ) (h g : Dir m r) :=
  action g (speed A B K h) + action h (matrix A B g.2.2)

theorem second_comm (h g : Dir m r) :
    second A B K h g - second A B K g h = action (comm g h) (matrix A B K) := by
  rw [second,second,speed,speed,act_add,act_add,← comm_action]; abel

def hess (U : ComplexMat m) (A B : Tall m r ℂ) (K : Sq r ℂ) (h g : Dir m r) :=
  pairing (speed A B K h) (speed A B K g) -
    pairing (U-matrix A B K) (second A B K h g)

theorem hess_symm (p : Critical U A B K) (h g : Dir m r) :
    hess U A B K h g=hess U A B K g h := by
  have v := central_act p.centre (comm g h)
  rw [← second_comm,p_sub,sub_eq_zero] at v
  rw [hess,hess,pairing_swap,v]

theorem hess_add (h g t : Dir m r) :
    hess U A B K h (g+t)=hess U A B K h g+hess U A B K h t := by
  have k : second A B K h (g+t) = second A B K h g+second A B K h t := by
    rw [second,second,second,add_act,Prod.snd_add,Prod.snd_add,core_add,act_add]
    abel
  have d : speed A B K (g+t)=speed A B K g + speed A B K t := map_add (velocity A B K) g t
  rw [hess,hess,hess,d,k,p_add,p_add]; abel

theorem hess_scale (h g : Dir m r) (c : ℂ) :
    hess U A B K h (c • g)=c * hess U A B K h g := by
  have k : second A B K h (c • g)=c • second A B K h g := by
    change action (c • g) _ + action h (matrix A B (c • g.2.2))=_
    rw [smul_act,core_smul,act_smul,second,smul_add]
  have d : speed A B K (c • g)=c • speed A B K g := map_smul (velocity A B K) c g
  rw [hess,hess,d,k,p_smul,p_smul,mul_sub]

def linearize (p : Critical U A B K) : Dir m r →ₗ[ℂ] Module.Dual ℂ (Dir m r) where
  toFun h := { toFun := hess U A B K h
               map_add' := hess_add h
               map_smul' := fun c g => hess_scale h g c }
  map_add' h g := by
    apply LinearMap.ext
    intro v
    change hess U A B K (h+g) v=hess U A B K h v + hess U A B K g v
    rw [hess_symm p,hess_add,hess_symm p h,hess_symm p g]
  map_smul' c h := by
    apply LinearMap.ext
    intro v
    change hess U A B K (c • h) v=c * hess U A B K h v
    rw [hess_symm p,hess_scale,hess_symm p h]

end SP03.Series.Flags.Bridge
end

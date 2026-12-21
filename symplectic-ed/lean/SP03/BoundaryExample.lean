module
public import SP03.BoundaryOrbit

/-! An exact complex datum with eight distinct regular parameter pairs. -/
@[expose] public section
noncomputable section
namespace SP03.Boundary
open Complex Matrix

def datum : ComplexMat 2 :=
  fromBlocks !![-1/2,0;0,1/2] !![-I/2,0;0,I/2]
    !![-I/2,0;0,-I/2] !![-1/2,0;0,-1/2]

def w0 (p : Param) : Pair → ℂ
  | (true,true) => 1+p.1*p.2
  | (true,false) => p.1+p.2
  | (false,true) => p.1-p.2
  | (false,false) => 1-p.1*p.2

theorem scores0 (p : Param) (a : Pair) : scores datum p a = w0 p a := by
  rcases a with ⟨a,b⟩
  cases a <;> cases b <;>
    simp [scores,datum,w0,tile,e,pairing,mul_vecMulVec,trace_vecMulVec,dotProduct,
      mulVec,Fin.sum_univ_two] <;> ring_nf <;> simp [I_sq] <;> ring

theorem first0 (p : Param) (a : Pair) :
    pairing datum (leftTile p a) = w0 (1,p.2) a - w0 (0,p.2) a := by
  rcases a with ⟨a,b⟩
  cases a <;> cases b <;>
    simp [datum,w0,leftTile,e,de,pairing,mul_vecMulVec,trace_vecMulVec,dotProduct,
      mulVec,Fin.sum_univ_two] <;> ring_nf <;> simp [I_sq] <;> ring

theorem second0 (p : Param) (a : Pair) :
    pairing datum (rightTile p a) = w0 (p.1,1) a - w0 (p.1,0) a := by
  rcases a with ⟨a,b⟩
  cases a <;> cases b <;>
    simp [datum,w0,rightTile,e,de,pairing,mul_vecMulVec,trace_vecMulVec,dotProduct,
      mulVec,Fin.sum_univ_two] <;> ring_nf <;> simp [I_sq] <;> ring

theorem eq0 (p : Param) :
    boundaryEq datum p = (2*p.1*(p.2^4-1),-2*p.2*(p.1^4-1)) := by
  have w : scores datum p = w0 p := funext (scores0 p)
  apply Prod.ext <;>
    simp [boundaryEq,Fintype.sum_prod_type,w,weight,first0,second0,w0] <;> ring

abbrev Signs := Bool × Bool × Bool
def sign (b : Bool) : ℂ := if b then 1 else -1
def seed (i : Signs) : Param :=
  if i.1 then (sign i.2.1,sign i.2.2 * I) else (sign i.2.1 * I,sign i.2.2)

theorem seed_injective : Function.Injective seed := by
  rintro ⟨a,b,c⟩ ⟨d,f,g⟩ h
  cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> cases g <;>
    first | rfl | norm_num [seed,sign,Complex.ext_iff] at h

theorem seed_properties (i : Signs) :
    (seed i).1^4 = 1 ∧ (seed i).2^4 = 1 ∧
    weight (scores datum (seed i)) (true,true) ≠ 0 := by
  have ni : (-I)^4 = 1 := by rw [show (-I)^4 = I^4 by ring,I_pow_four]
  rcases i with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;>
    norm_num [weight,scores0,w0,seed,sign,I_pow_four,ni,Complex.ext_iff]

theorem seed_zero (i : Signs) : boundaryEq datum (seed i) = 0 := by
  obtain ⟨a,b,_⟩ := seed_properties i
  simp [eq0,a,b]

theorem boundary_deriv (p z : Param) (x : p.1^4 = 1) (y : p.2^4 = 1) :
    HasDerivAt (fun t : ℂ => boundaryEq datum (p + t • z))
      (8*p.1*p.2^3*z.2, -8*p.2*p.1^3*z.1) 0 := by
  let a := line_deriv p.1 z.1
  let b := line_deriv p.2 z.2
  have h := ((a.const_mul 2).mul ((b.pow 4).sub_const 1)).prodMk
    ((b.const_mul (-2)).mul ((a.pow 4).sub_const 1))
  simp only [eq0,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
  convert h using 1
  simp only [Pi.pow_apply,zero_smul,add_zero,x,y,sub_self,mul_zero,zero_add]
  apply Prod.ext <;> simp <;> ring

theorem seed_regular (i : Signs) : RegularAt (boundaryEq datum) (seed i) := by
  obtain ⟨a,b,_⟩ := seed_properties i
  let p := seed i
  have nx : p.1 ≠ 0 := by intro h; change p.1^4 = 1 at a; simp [h] at a
  have ny : p.2 ≠ 0 := by intro h; change p.2^4 = 1 at b; simp [h] at b
  have nz₁ : 8*p.1*p.2^3 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) nx) (pow_ne_zero _ ny)
  have nz₂ : -8*p.2*p.1^3 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ny) (pow_ne_zero _ nx)
  intro z
  let v : Param := (z.2/(-8*p.2*p.1^3),z.1/(8*p.1*p.2^3))
  refine ⟨v,?_⟩
  have h := boundary_deriv p v a b
  dsimp only [v] at h
  rwa [mul_div_cancel₀ _ nz₁,mul_div_cancel₀ _ nz₂,Prod.mk.eta] at h
end SP03.Boundary
end

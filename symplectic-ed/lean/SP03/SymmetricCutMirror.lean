module
public import SP03.SymmetricCutTranspose

/-! A quarter turn of the isolated pair interchanges the mirror signs and preserves transpose parity. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open Series.Gauge.Plane.Pole.Cut.Verify.SymmetricMarks
open PrimeFiber PrimeLift
set_option maxHeartbeats 2000000

open Module
variable {x : Params}

theorem mirror_both {y : A x} (h : y ∈ both x) : mu x y ∈ both x := by
  obtain ⟨u,v⟩ := negative_mem.mp h
  apply negative_mem.mpr
  exact ⟨odd_iff.mpr (by rw [← mu_sigma,odd_iff.mp u,map_neg]),by rw [tau_mu,v,map_neg]⟩

namespace Pair
def mask : Fan.Mask 3 := fun i => decide (i = 1)
abbrev zero : Fan.Mask 3 := fun _ => false
abbrev p : I → I := Fan.perm mask
abbrev c : I → ℂ := Fan.coeff mask zero
abbrev P : M := Fan.rotation mask zero
def swap : Label → Label := Sum.map p id
theorem p2 (i : I) : p (p i)=i := Fan.perm_inv _ _
theorem sq (i : I) : c i * c i=1 := Fan.coeff_sq _ _ _
theorem fixed (f : ℂ ≃+* ℂ) (i : I) : f (c i)=c i := by
  have h (v : Fan.Mask 3) (k : Fin 4) : f (Fan.signAt v k)=Fan.signAt v k := by
    unfold Fan.signAt; split <;> simp
  cases i <;> simp [c,Fan.coeff,h]

theorem bit (i : Fin 4) : Fan.bit mask i = decide (i=2) := by revert i; decide +kernel
theorem pc (i : I) : c i * c (p i) = sg i := by
  rcases i with i|i <;> by_cases h : i=2 <;>
    simp [p,c,Fan.perm,Fan.coeff,Fan.signAt,bit,sg,Odd.Split.sg,Pencil.halfIdx,h,
      show ∀ i, Fan.bit zero i=false by decide +kernel]

theorem pe (i : I) : eps (p i) = sg i * eps i := by
  rcases i with i|i <;> by_cases h : i=2 <;>
    simp [p,Fan.perm,bit,sg,Odd.Split.sg,Pencil.halfIdx,eps,Triple.parity,h]

theorem ps (i : I) : sg (p i)=sg i := by
  rw [← pc,← pc i,p2,mul_comm]

theorem rotate_data {f : ℂ ≃+* ℂ} (e : ∀ i, f (x i) = x (swap i)) (i j : I) :
    f (data x i j) = c i * data x (p i) (p j) * c j := by
  have law : ∀ i j, slot (p i) (p j) = (slot i j).map swap := by decide +kernel
  have r : ∀ i j, slot i j ≠ none → i≠j → p i = i ∧ p j = j ∧
      Pencil.halfIdx i ≠ 2 ∧ Pencil.halfIdx j ≠ 2 := by decide +kernel
  have b (i) (h : Pencil.halfIdx i ≠ 2) : c i=1 := by
    cases i <;> simp only [Pencil.halfIdx,Sum.elim_inl,Sum.elim_inr,id_eq] at h <;>
      simp [c,Fan.coeff,Fan.signAt,bit,h,show ∀ i, Fan.bit zero i=false by decide +kernel]
  by_cases t : i=j
  · subst j
    simp only [data,of_apply,slot,ite_true,Option.elim_some,e]
    rw [mul_right_comm (c i),sq,one_mul]
    rfl
  simp only [data,of_apply,law i j]
  cases k : slot i j with
  | none => simp
  | some l =>
    obtain ⟨_,_,h,u⟩ := r i j (by rw [k]; simp) t
    simp [e,b i h,b j u]

def rotate (Y : Mat 4 (A x)) := (alg x).mapMatrix P * Y * ((alg x).mapMatrix P)ᵀ

theorem entry (Y : Mat 4 (A x)) (i j : I) :
    rotate Y i j=alg x (c i) * Y (p i) (p j) * alg x (c j) := by
  have h (k l : I) : (alg x).mapMatrix P k l = if p k=l then alg x (c k) else 0 := by
    change alg x (if p k=l then c k else 0)=_
    split <;> simp
  simp only [rotate,Matrix.mul_apply,transpose_apply,h,ite_mul,mul_ite,zero_mul,
    mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem mult (Y W : Mat 4 (A x)) : rotate (Y*W) = rotate Y * rotate W := by
  have h : ((alg x).mapMatrix P)ᵀ * (alg x).mapMatrix P=1 := by
    rw [show ((alg x).mapMatrix P)ᵀ=(alg x).mapMatrix Pᵀ from rfl,← map_mul,
      (Fan.rot_rigid mask zero).orth,map_one]
  unfold rotate
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc _ ((alg x).mapMatrix P),h,Matrix.one_mul]

theorem form (x : Params) : rotate (-Matrix.J (Fin 4) (A x)) = -Matrix.J (Fin 4) (A x) := by
  have h : (alg x).mapMatrix (std 4 ℂ) = -Matrix.J (Fin 4) (A x) := by
    rw [std,map_neg]; congr 1; exact Matrix.map_J _ (alg x)
  have s := congrArg (alg x).mapMatrix (sp_reverse (Fan.rot_rigid mask zero).sp)
  rw [map_mul,map_mul,h] at s
  exact s

theorem solution (x : Params) : eqs (rotate (U x)) (rotate (Z x))=0 := by
  have add (Y W : Mat 4 (A x)) : rotate (Y+W) = rotate Y+rotate W := by
    simp [rotate,Matrix.mul_add,Matrix.add_mul]
  have sub (Y W : Mat 4 (A x)) : rotate (Y-W) = rotate Y-rotate W := by
    simp [rotate,Matrix.mul_sub,Matrix.sub_mul]
  have tr (Y : Mat 4 (A x)) : rotate Yᵀ = (rotate Y)ᵀ := by
    simp [rotate,Matrix.mul_assoc]
  have z : rotate (0 : Mat 4 (A x))=0 := by simp [rotate]
  have t := congrArg rotate (point x)
  simpa only [eqs,add,sub,tr,mult,form,z] using t

structure Lift (x : Params) where
  f : ℂ ≃+* ℂ
  law : ∀ i, f (x i)=x (swap i)

theorem sw2 (i : Label) : swap (swap i) = i := by cases i <;> simp [swap,p2]
theorem exists_lift (a : AlgebraicIndependent ℚ x) : Nonempty (Lift x) := by
  obtain ⟨f,k⟩ := conjugate a (a.comp swap (show Function.LeftInverse swap swap from sw2).injective)
  exact ⟨⟨f,k⟩⟩

namespace Lift
variable (t : Lift x)
def rev : Lift x where
  f := t.f.symm
  law i := by apply t.f.injective; rw [RingEquiv.apply_symm_apply,t.law,sw2]

theorem ok : eqs (((alg x).comp t.f.toRingHom).mapMatrix (data x)) (rotate (Z x))=0 := by
  have h : ((alg x).comp t.f.toRingHom).mapMatrix (data x) = rotate (U x) := by
    ext i j
    rw [entry]
    change alg x (t.f (data x i j)) = alg x _ * alg x (data x (p i) (p j)) * alg x _
    rw [rotate_data t.law,map_mul,map_mul]
  rw [h,solution]

def shift : A x →+* A x := pull t.ok

theorem scalar (z : ℂ) : t.shift (alg x z) = alg x (t.f z) := pull_alg t.ok z
theorem on_coord (i j) :
    t.shift (coord x i j)=alg x (c i) * coord x (p i) (p j) * alg x (c j) :=
  (pull_coord t.ok i j).trans (entry _ i j)

theorem square (y : A x) : t.rev.shift (t.shift y)=sigma x y := by
  have e : t.rev.shift.comp t.shift = (sigma x).toRingHom := by
    apply on_coords
    · intro z
      change t.rev.shift (t.shift (alg x z))=sigma x (alg x z)
      rw [t.scalar,t.rev.scalar,sigma_alg]
      exact congrArg (alg x) (t.f.symm_apply_apply z)
    intro i j
    change t.rev.shift (t.shift (coord x i j))=sigma x (coord x i j)
    rw [t.on_coord,map_mul,map_mul,t.rev.scalar,t.rev.scalar,fixed,fixed,t.rev.on_coord,
      p2,p2,sigma_coord,← pc,← pc j,map_mul,map_mul]
    ring
  exact DFunLike.congr_fun e y

theorem injective : Function.Injective t.shift := by
  intro y z h
  have k := congrArg t.rev.shift h
  rw [t.square,t.square] at k
  have l := congrArg (sigma x) k
  change (sign x).flip ((sign x).flip y)=(sign x).flip ((sign x).flip z) at l
  rwa [Odd.Signs.invol,Odd.Signs.invol] at l

theorem comm (y : A x) : t.shift (sigma x y)=sigma x (t.shift y) := by
  have e : t.shift.comp (sigma x).toRingHom = (sigma x).toRingHom.comp t.shift := by
    apply on_coords
    · intro z
      change t.shift (sigma x (alg x z))=sigma x (t.shift (alg x z))
      rw [sigma_alg,t.scalar,sigma_alg]
    intro i j
    change t.shift (sigma x (coord x i j))=sigma x (t.shift (coord x i j))
    simp only [sigma_coord,map_mul,t.scalar,fixed_sg,t.on_coord,sigma_alg,ps]
    ring
  exact DFunLike.congr_fun e y

theorem transpose (y : A x) : tau x (t.shift y)=t.shift (tau x y) := by
  have e : (tau x).toRingHom.comp t.shift = t.shift.comp (tau x).toRingHom := by
    apply on_coords
    · intro z
      change tau x (t.shift (alg x z))=t.shift (tau x (alg x z))
      rw [tau_alg,t.scalar,tau_alg]
    intro i j
    change tau x (t.shift (coord x i j))=t.shift (tau x (coord x i j))
    simp only [t.on_coord,map_mul,tau_alg,tau_coord]
    ring
  exact DFunLike.congr_fun e y

theorem keeps (y : A x) (h : y ∈ both x) : t.shift y ∈ both x := by
  obtain ⟨k,z⟩ := negative_mem.mp h
  exact negative_mem.mpr ⟨odd_iff.mpr (by rw [← t.comm,odd_iff.mp k,map_neg]),
    by rw [t.transpose,z,map_neg]⟩

theorem reflect (y : A x) : mu x (t.shift y)=sigma x (t.shift (mu x y)) := by
  have e : (mu x).toRingHom.comp t.shift =
      (sigma x).toRingHom.comp (t.shift.comp (mu x).toRingHom) := by
    apply on_coords
    · intro z
      change mu x (t.shift (alg x z))=sigma x (t.shift (mu x (alg x z)))
      rw [mu_alg,t.scalar,sigma_alg,mu_alg]
    intro i j
    change mu x (t.shift (coord x i j))=sigma x (t.shift (mu x (coord x i j)))
    have h (k : I) : t.f (eps k)=eps k := by cases k <;> simp [eps,Triple.parity]
    simp only [mu_coord,t.on_coord,map_mul,t.scalar,mu_alg,sigma_alg,sigma_coord,ps,pe,h]
    ring
  exact DFunLike.congr_fun e y

end Lift
end Pair

theorem mirror_half (a : AlgebraicIndependent ℚ x) :
    finrank ℂ (both x) = 2 * finrank ℂ (joint x) := by
  let := (length a).1
  obtain ⟨t⟩ := Pair.exists_lift a
  apply halves _ _ mu2 (fun _ h => mirror_both h) t.f t.shift t.injective t.scalar t.keeps
  intro y h
  rw [t.reflect,odd_iff.mp (negative_mem.mp (t.keeps _ (mirror_both h))).1]

theorem degree_eight (a : AlgebraicIndependent ℚ x) :
    edDegree 4 = 2176 + 8 * finrank ℂ (joint x) := by
  rw [degree a,transpose_half a,mirror_half a]
  ring

#print axioms degree_eight

end SP03.SymmetricCut
end

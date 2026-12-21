module
public import SP03.FourSplitFixed

/-! The character-twisted action and projector on the entire affine algebra. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

open Module MvPolynomial
theorem flip_add (g h : Masks) (x : A d) :
    (op d (g+h)).flip x = (op d g).flip ((op d h).flip x) := by
  have e : (op d (g+h)).subst = (op d g).subst.comp (op d h).subst := by
    ext i : 1
    simp only [AlgHom.comp_apply,SP03.Odd.Signs.subst,aeval_X,PrimeFiber.entries,
      SP03.Odd.Signs.entry,generic,of_apply,map_mul,AlgHom.commutes,op,sg_add]
    ring
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  change SP03.Odd.Signs.cls _ ((op d (g+h)).subst p) = _
  rw [e]
  rfl

def chi (g : Masks) := Census.sign (g.1+g.2.1+g.2.2)

theorem chi_add (g h : Masks) : chi (g+h)=chi g * chi h := by
  unfold chi
  rw [← sign_add]
  simp only [Prod.fst_add,Prod.snd_add]
  congr 1; abel

def rep (d : I₄ → ℂ) (g : Masks) : Module.End ℂ (A d) := chi g • (op d g).flip.toLinearMap

theorem rep_add (g h : Masks) : rep d (g+h) = rep d g * rep d h := by
  apply LinearMap.ext
  intro x
  simp only [rep,chi_add,mul_apply_eq_comp,LinearMap.smul_apply,AlgHom.toLinearMap_apply,
    flip_add,mul_smul,map_smul]
  exact smul_comm _ _ _

theorem rep_zero (d : I₄ → ℂ) : rep d 0=1 := by
  apply LinearMap.ext
  intro x
  have t := flip_add 0 0 x
  rw [zero_add,SP03.Odd.Signs.invol] at t
  simp only [rep,LinearMap.smul_apply,AlgHom.toLinearMap_apply,t,one_apply_eq_self]
  rw [show chi 0=1 by simp [chi,Census.sign],one_smul]

def fourier (d : I₄ → ℂ) : Module.End ℂ (A d) := ∑ g, rep d g

theorem rep_mul (g : Masks) : rep d g * fourier d = fourier d := by
  rw [fourier,Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.addLeft g) _ _ fun h => (rep_add g h).symm

theorem square (d : I₄ → ℂ) : fourier d * fourier d = (8:ℂ) • fourier d := by
  conv => lhs; lhs; rw [fourier]
  rw [Finset.sum_mul]
  simp only [rep_mul,Finset.sum_const,Finset.card_univ,show Fintype.card Masks = 8 by decide,
    ← Nat.cast_smul_eq_nsmul ℂ]
  norm_num

end SP03.Triple.FourSplit
end

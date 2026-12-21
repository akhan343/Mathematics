module
public import SP03.FourSplitSixteen
public import SP03.TripleMirror

/-! Off-block sign reversal on the coordinate algebra of the diagonal scheme. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit
open Matrix Matching Census PrimeLift PrimeFiber
variable {m n t : ℕ} {d : Idx 4 → ℂ}

theorem reflected (d : I₄ → ℂ) : eqs ((alg d).mapMatrix (diagonal d)) (mirror (Z d))=0 := by
  have e : (alg d).mapMatrix (diagonal d) = diagonal (fun i => alg d (d i)) := by
    ext i j; by_cases h : i=j <;> simp [h]
  rw [e]
  apply mirror_eqs
  rw [← e]; exact point _

def mu (d : I₄ → ℂ) : A d →ₐ[ℂ] A d :=
  { pull (reflected d) with commutes' := pull_alg (reflected d) }

abbrev eps : I₄ → ℂ := parity ℂ

theorem eps2 (i : I₄) : eps i * eps i = 1 := by cases i <;> simp [eps,parity]

theorem mu_coord (i j) :
    mu d (coord d i j)=alg d (eps i) * coord d i j * alg d (eps j) := by
  have h (k : I₄) : alg d (eps k) = parity (A d) k := by cases k <;> simp [eps,parity]
  change pull (reflected d) (coord d i j)=_
  rw [pull_coord,mirror,mul_diagonal,diagonal_mul,h,h]; rfl

theorem mu_alg (z : ℂ) : mu d (alg d z) = alg d z := (mu d).commutes z

theorem mu2 (x : A d) : mu d (mu d x)=x := by
  have e : (mu d).toRingHom.comp (mu d).toRingHom=RingHom.id (A d) := by
    apply on_coords
    · intro z; exact (congrArg (mu d) (mu_alg z)).trans (mu_alg z)
    intro i j
    change mu d (mu d (coord d i j))=coord d i j
    rw [mu_coord,map_mul,map_mul,mu_alg,mu_alg,mu_coord]
    calc
      _ = alg d (eps i * eps i) * coord d i j * alg d (eps j * eps j) := by
        simp only [map_mul]; ring
      _ = _ := by rw [eps2,eps2,map_one,one_mul,mul_one]
  exact DFunLike.congr_fun e x

theorem mu_tau (x : A d) : tau d (mu d x)=mu d (tau d x) := by
  have e : (tau d).toRingHom.comp (mu d).toRingHom=(mu d).toRingHom.comp (tau d).toRingHom := by
    apply on_coords
    · intro z
      change tau d (mu d (alg d z))=mu d (tau d (alg d z))
      rw [mu_alg,tau_alg,mu_alg]
    intro i j
    change tau d (mu d (coord d i j))=mu d (tau d (coord d i j))
    rw [mu_coord,map_mul,map_mul,tau_alg,tau_alg,tau_coord,mu_coord]
    ring
  exact DFunLike.congr_fun e x

theorem mu_comm (g : Masks) (x : A d) : turnA d g (mu d x)=mu d (turnA d g x) := by
  have e : (turnA d g).toRingHom.comp (mu d).toRingHom =
      (mu d).toRingHom.comp (turnA d g).toRingHom := by
    apply on_coords
    · intro z
      change turnA d g (mu d (alg d z))=mu d (turnA d g (alg d z))
      rw [mu_alg,turn_alg,mu_alg]
    intro i j
    change turnA d g (mu d (coord d i j))=mu d (turnA d g (coord d i j))
    simp only [mu_coord,map_mul,turn_alg,mu_alg,turn_coord]
    ring
  exact DFunLike.congr_fun e x

theorem mu_minus {x : A d} (h : x ∈ minus d) : mu d x ∈ minus d := by
  obtain ⟨p,q⟩ := mem_minus.mp h
  refine mem_minus.mpr ⟨?_,by rw [mu_tau,q,map_neg]⟩
  rw [sector_iff] at p ⊢
  intro g
  change turnA d g _=_
  rw [mu_comm]
  exact (congrArg (mu d) (p g)).trans (map_smul _ _ _)

end SP03.Triple.FourSplit
end

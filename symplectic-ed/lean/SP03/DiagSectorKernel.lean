module
public import SP03.DiagSectorOrbits

/-! Regular evaluation and its complementary ideal, retaining the entire length at singular points. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit.Diagonal
open Matrix Matching Census PrimeLift PrimeFiber Module
variable {d : I₄ → ℂ} {n : ℕ}

def read (Y : Reg d) : A d →ₐ[ℂ] ℂ := value ⟨_,Y.property.1⟩
def readings (d : I₄ → ℂ) : A d →ₐ[ℂ] Reg d → ℂ := AlgHom.pi read
def residual (d : I₄ → ℂ) := LinearMap.ker (readings d).toLinearMap

theorem mem {x : A d} : x ∈ residual d ↔ ∀ Y : Reg d, read Y x=0 := by
  change (readings d x=0) ↔ _
  exact ⟨fun h Y => congrFun h Y,fun h => funext h⟩

theorem residual_mul (q : A d) {x : A d} (h : x ∈ residual d) : q*x ∈ residual d := by
  rw [mem] at h ⊢
  intro Y; rw [map_mul,h,mul_zero]

theorem onto (d : I₄ → ℂ) : Function.Surjective (readings d) := by
  intro t
  obtain ⟨p,h⟩ := SP03.Odd.Signs.interp (fun Y : Reg d => Y.val) Subtype.val_injective t
  exact ⟨SP03.Odd.Signs.cls (diagonal d) p,funext h⟩

theorem residual_dim (d : I₄ → ℂ) [Module.Finite ℂ (A d)] :
    Nat.card (Reg d) + finrank ℂ (residual d) = finrank ℂ (A d) := by
  let := Fintype.ofFinite (Reg d)
  have k := (readings d).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (show Function.Surjective (readings d).toLinearMap from onto d),
     finrank_top,finrank_pi,← Nat.card_eq_fintype_card] at k
  exact k

theorem read_const (Y : Reg d) (z : ℂ) : read Y (alg d z)=z := (read Y).commutes z
theorem read_coord (Y : Reg d) (i j : I₄) : read Y (coord d i j)=Y.val i j :=
  value_coord ⟨_,Y.property.1⟩ _ _

theorem agree {f g : A d →+* ℂ}
    (c : ∀ z, f (alg d z)=g (alg d z)) (t : ∀ i j, f (coord d i j)=g (coord d i j)) :
    f = g := by
  let q := Ideal.Quotient.mk (ideal (diagonal d))
  have k : f.comp q = g.comp q := by
    apply MvPolynomial.ringHom_ext
    · exact c
    exact fun u => t u.1 u.2
  apply RingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun k p

theorem stable {u : A d →+* A d} {f : ℂ →+* ℂ} (c : ∀ z, u (alg d z)=alg d (f z))
    (w : ∀ Y : Reg d, ∃ Z : Reg d, ∀ i j, read Y (u (coord d i j))=f (Z.val i j))
    {x : A d} (h : x ∈ residual d) : u x ∈ residual d := by
  rw [mem] at h ⊢
  intro Y
  obtain ⟨Z,e⟩ := w Y
  have t : (read Y).toRingHom.comp u=f.comp (read Z).toRingHom := by
    apply agree
    · intro z; change read Y (u (alg d z))=f (read Z (alg d z))
      rw [c,read_const,read_const]
    intro i j
    change read Y (u (coord d i j))=f (read Z (coord d i j))
    rw [read_coord,e]
  exact (DFunLike.congr_fun t x).trans ((congrArg f (h Z)).trans (map_zero _))

theorem spin_stable (g : Masks) {x : A d} (h : x ∈ residual d) : turnA d g x ∈ residual d := by
  apply stable (u:=(turnA d g).toRingHom) (f:=RingHom.id ℂ) (turn_alg g) _ h
  intro Y
  refine ⟨⟨_,spin_good g Y.property⟩,fun i j => ?_⟩
  change read Y (turnA d g (coord d i j))=spin g Y.val i j
  rw [turn_coord,map_mul,map_mul,read_const,read_const,read_coord,spin_entry]

theorem tr_stable {x : A d} (h : x ∈ residual d) : tau d x ∈ residual d := by
  apply stable (u:=(tau d).toRingHom) (f:=RingHom.id ℂ) tau_alg _ h
  intro Y
  refine ⟨⟨_,Asym.trans_good Y.property⟩,fun i j => ?_⟩
  change read Y (tau d (coord d i j))=Y.val j i
  rw [tau_coord,read_coord]

theorem mu_stable {x : A d} (h : x ∈ residual d) : mu d x ∈ residual d := by
  apply stable (u:=(mu d).toRingHom) (f:=RingHom.id ℂ) mu_alg _ h
  intro Y
  refine ⟨⟨_,Asym.mirror_good Y.property⟩,fun i j => ?_⟩
  change read Y (mu d (coord d i j))=mirror Y.val i j
  rw [mu_coord,map_mul,map_mul,read_const,read_const,read_coord,mirror,mul_diagonal,diagonal_mul]

end SP03.Triple.FourSplit.Diagonal
end

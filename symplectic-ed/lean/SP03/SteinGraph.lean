module
public import SP03.SteinSimple

/-! Each generic preimage gives a generic point of the graph. -/
@[expose] public section
noncomputable section
namespace SP03.Stein
open Matrix
variable {m : ℕ}

variable {ι : Type}

def directions (x : ι → ℂ) : Derivation ℚ ℂ ℂ →ₗ[ℂ] (ι → ℂ) where
  toFun δ := δ ∘ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem swap_section [Finite ι] {x y : ι → ℂ} (a : AlgebraicIndependent ℚ x)
    (k : ∀ δ : Derivation ℚ ℂ ℂ, (∀ i, δ (y i)=0) → ∀ i, δ (x i)=0) :
    ∃ L : (ι → ℂ) →ₗ[ℂ] Derivation ℚ ℂ ℂ, (directions x).comp L=LinearMap.id ∧
    Function.Surjective ((directions y).comp L) := by
  have s : Function.Surjective (directions x) := fun v => by
    obtain ⟨δ,h⟩ := independent_free a v
    exact ⟨δ,funext h⟩
  obtain ⟨L,h⟩ := (directions x).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr s)
  have inj : Function.Injective ((directions y).comp L) := by
    rw [injective_iff_map_eq_zero]
    intro z e
    have r : directions x (L z)=0 := funext (k (L z) (congrFun e))
    exact (LinearMap.congr_fun h z).symm.trans r
  exact ⟨L,h,LinearMap.surjective_of_injective inj⟩

theorem swap_equal [Finite ι] {x y : ι → ℂ} (a : AlgebraicIndependent ℚ x)
    (k : ∀ δ : Derivation ℚ ℂ ℂ, (∀ i, δ (y i)=0) → ∀ i, δ (x i)=0)
    {δ ε : Derivation ℚ ℂ ℂ} (h : directions x δ=directions x ε) :
    directions y δ=directions y ε := by
  obtain ⟨L,j,s⟩ := swap_section a k
  obtain ⟨z,r⟩ := s (directions y (δ-ε))
  have t : directions y (L z-(δ-ε))=0 := by rw [map_sub,show directions y (L z)=_ from r,sub_self]
  have u : directions x (L z-(δ-ε))=0 := funext (k (L z-(δ-ε)) (congrFun t))
  rw [map_sub,show directions x (L z)=z from LinearMap.congr_fun j z,map_sub,h,sub_self,sub_zero] at u
  have w : z=0 := u
  rw [w,map_zero,map_sub,eq_comm,sub_eq_zero] at r
  exact r

variable {b c d Y : Sq m}

theorem graph_constant (o : Omega Y) (w : psi b c Y=d) :
    ∀ δ : Derivation ℚ ℂ ℂ, (∀ i, δ (entries b c Y i)=0) → ∀ i, δ (entries b c d i)=0 := by
  intro δ h
  have k : b.map δ=0 := Matrix.ext fun i j => h (.inl (i,j))
  have l : c.map δ=0 := Matrix.ext fun i j => h (.inr (.inl (i,j)))
  have t : Y.map δ=0 := Matrix.ext fun i j => h (.inr (.inr (i,j)))
  rintro (p|p|⟨i,j⟩)
  · exact h (.inl p)
  · exact h (.inr (.inl p))
  have e := (num_spec o b c).trans (congrArg (den Y^2 • ·) w)
  have s := matrix_slope δ k l e i j
  simp only [t,smul_zero,add_zero] at s
  exact (mul_eq_zero.mp (s.unique (hasDerivAt_const _ _))).resolve_left (pow_ne_zero 2 (den_ne.mpr o))

theorem graph_independent (a : Independent b c d) (o : Omega Y) (w : psi b c Y=d) :
    Independent b c Y := by
  obtain ⟨L,_,s⟩ := swap_section a (graph_constant o w)
  apply Series.free_independent
  intro r
  obtain ⟨v,e⟩ := s r
  exact ⟨L v,congrFun e⟩

end SP03.Stein

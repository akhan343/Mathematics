module
public import SP03.OrbitRing

/-! Independence over the sparse function field via specialization of the infinitesimal orbit. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Compress
open Matrix PrimeLift PrimeFiber MvPolynomial Module
variable {m : ℕ} {K : Type} [Field K]

abbrev Block (m : ℕ) (K : Type) := Matrix (Fin m) (Fin m) K
abbrev Gen (m : ℕ) (K : Type) := Block m K × Block m K

def action (B : Block m K) : Mat m K :=
  fromBlocks (B - Bᵀ) (B + Bᵀ) (-(B + Bᵀ)) (B - Bᵀ)

theorem action_skew (B : Block m K) : (action B)ᵀ = -action B := by
  simp [action,fromBlocks_transpose,fromBlocks_neg,neg_sub,add_comm]

theorem action_comm (B : Block m K) : J₀ m K * action B = action B * J₀ m K := by
  change std m K * action B = action B * std m K
  simp [std_blocks,action,fromBlocks_multiply]

theorem action_add (B D : Block m K) :
    action (B+D) = action B + action D := by
  rw [action,action,action,fromBlocks_add,transpose_add]
  congr 1 <;> abel

theorem action_smul (t : K) (B : Block m K) :
    action (t • B) = t • action B := by
  simp [action,fromBlocks_smul,smul_sub,smul_add]

def move (V : Mat m K) : Gen m K →ₗ[K] Mat m K where
  toFun p := action p.1 * V + V * action p.2
  map_add' p q := by
    simp only [Prod.fst_add,Prod.snd_add,action_add,Matrix.add_mul,Matrix.mul_add]
    abel
  map_smul' t p := by simp [action_smul,smul_add]

theorem movement (f : K →+* ℂ) (V : Mat m K) (p : Gen m K) :
    f.mapMatrix (move V p)=orbitMap (f.mapMatrix V) (f.mapMatrix p.1,f.mapMatrix p.2) := by
  have a (B : Block m K) : f.mapMatrix (action B)=generator (f.mapMatrix B) := by
    ext i j
    cases i <;> cases j <;> simp [action,SP03.generator,RingHom.mapMatrix_apply]
  change f.mapMatrix (action p.1 * V + V * action p.2)=_
  rw [map_add,map_mul,map_mul,a,a]
  rfl

theorem rank_witness (m : ℕ) : ∃ f : Coeff m →+* ℂ,
    Function.Injective (orbitMap (f.mapMatrix (sparse m))) := by
  let e := Fintype.equivFin (Idx m)
  let d (i) : ℂ := ((e i).val : ℂ)
  have inj : Function.Injective fun i => (d i)^2 := by
    intro i j t
    have r : (e i).val^2 = (e j).val^2 := by
      change ((e i).val : ℂ)^2 = ((e j).val : ℂ)^2 at t
      exact_mod_cast t
    exact e.injective (Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) r))
  obtain ⟨U,g,_⟩ := witnesses m
  let V : ComplexMat m := of fun i j => if (i,j)∈positions m then U i j else 0
  let w (t : ℂ) (i : Param m) := flat (V+t • diagonal d) i.val
  have p : ∀ i, PolyFn fun t => w t i :=
    fun i => (PolyFn.const _).add (PolyFn.var.mul (.const _))
  have z : w 0=flat U ∘ (fun i : Param m => i.val) := by
    funext i
    simp [w,V,flat]
  have inf := independent_infinite (u:=w) p (by rw [z]; exact g.comp _ Subtype.val_injective)
  have b := injective_pencil (orbitMap V) _ (diagonal_orbit inj)
  obtain ⟨t,a,h⟩ := inf.exists_notMem_finite b
  have j : Function.Injective (MvPolynomial.aeval (R:=ℚ) (w t)).toRingHom := a
  let φ : Coeff m →+* ℂ := IsFractionRing.lift j
  have y : φ.mapMatrix (sparse m)=V+t • diagonal d := by
    ext i k
    change φ (sparse m i k)=_
    by_cases l : (i,k)∈positions m
    · rw [sparse,of_apply,dite_eq_left l]
      exact (IsFractionRing.lift_algebraMap j (X ⟨(i,k),l⟩)).trans (aeval_X _ _)
    have ne : i≠k := fun v => l (v ▸ diagonal_position _)
    simp [sparse,V,l,diagonal_apply_ne _ ne]
  refine ⟨φ,?_⟩
  rw [y,orbit_linear]
  exact not_not.mp h

theorem move_inj (m : ℕ) : Function.Injective (move (sparse m)) := by
  obtain ⟨f,b⟩ := rank_witness m
  intro p q h
  have e := congrArg f.mapMatrix h
  rw [movement,movement] at e
  have r := b e
  exact Prod.ext (Matrix.map_injective f.injective (congrArg Prod.fst r))
    (Matrix.map_injective f.injective (congrArg Prod.snd r))

end SP03.Series.Gauge.Plane.Pole.Compress
end

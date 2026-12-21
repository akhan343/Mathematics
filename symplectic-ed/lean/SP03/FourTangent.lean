module
public import SP03.FourCell

/-! The same four by four matrix controls the pencil variation and the amplitudes. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Slice.Four
open Matrix
variable {m : ℕ} {R : Type} [CommRing R]

open TrivSqZeroExt
def base : Jet →+* ℂ := (fstHom ℂ ℂ ℂ).toRingHom
def delta (p : V Jet) : V ℂ := ![(p 0).snd,(p 1).snd,-2*(p 2).snd,-2*(p 3).snd]

theorem variation {a b : ℂ} {p v : V Jet}
    (h : Cell (liftC a) (liftC b) p v) : row (base ∘ v) ⬝ᵥ delta p = 0 := by
  obtain ⟨l,k,g,e⟩ := h
  have l₀ := congrArg fst l
  have k₀ := congrArg fst k
  have g₀ := congrArg fst g
  have e₀ := congrArg fst e
  replace l := congrArg snd l
  replace k := congrArg snd k
  replace g := congrArg snd g
  replace e := congrArg snd e
  have u (x : Jet) : base x=x.fst := rfl
  simp only [fst_sub,DualNumber.snd_mul,fst_mul,snd_sub] at l k g e l₀ k₀ g₀ e₀
  simp only [show (liftC a).snd=0 from rfl,show (liftC b).snd=0 from rfl,
    zero_mul,add_zero] at l k g e
  simp [row,delta,dotProduct,Fin.sum_univ_succ,u]
  linear_combination (v 0).fst*l + (v 1).fst*k + (v 2).fst*g + (v 3).fst*e -
    (v 0).snd*l₀ - (v 1).snd*k₀ - (v 2).snd*g₀ - (v 3).snd*e₀

theorem Cell.lift {a b : ℂ} {p v : V ℂ} (h : Cell a b p v) :
    Cell (liftC a) (liftC b) (liftC ∘ p) (liftC ∘ v) := by
  simp only [Cell,Function.comp_apply,← map_mul,← map_sub,h.1,h.2.1,h.2.2.1,h.2.2.2,and_self]

theorem vanishing {x : Jet} (e : x.fst ≠ 0) (b : x^2=(liftC x.fst)^2) :
    x=liftC x.fst := by
  refine TrivSqZeroExt.ext rfl ?_
  have s := congrArg snd b
  simp only [pow_two,DualNumber.snd_mul,show (liftC x.fst).snd=0 from rfl,zero_mul,
    mul_zero,zero_add,mul_comm x.fst] at s
  exact (mul_eq_zero.mp (add_self_eq_zero.mp s)).resolve_right e

theorem row_map {R' : Type} [CommRing R'] (f : R →+* R') (v : V R) :
    row (f ∘ v)=f ∘ row v := by
  funext i
  fin_cases i <;> simp [row]

theorem map_F {R' : Type} [CommRing R'] (f : R →+* R') (a b : R) (u : V R) :
    F (f a) (f b) (f ∘ u)=f (F a b u) := by simp [F,map_ofNat]

def spanMat (v : Fin 4 → V ℂ) : Sq 4 ℂ := of fun i j => row (v i) j

theorem parameter_fixed {n : Fin 4 → Idx m} {d : Idx m → ℂ} {q : V Jet}
    {w : Idx m → V Jet} (h : ∀ i, Cell (liftC (d i)) (liftC (d (Sum.swap i))) q (w i))
    (k : IsUnit (spanMat (fun j => base ∘ w (n j))).det) :
    q=liftC ∘ (base ∘ q) := by
  have e : delta q=0 := by
    apply mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr k)
    rw [mulVec_zero]
    exact funext fun i => variation (h (n i))
  funext i
  refine TrivSqZeroExt.ext rfl ?_
  change (q i).snd=0
  have t := congrFun e i
  fin_cases i <;> simpa [delta] using t

end SP03.Series.Gauge.Slice.Four
end

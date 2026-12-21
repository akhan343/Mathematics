module
public import SP03.CutScores
public import SP03.CensusOrbit

/-! A specialization on a single independent six-entry diagonal. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift


abbrev p := 1009
instance : Fact (Nat.Prime p) := ⟨by norm_num [p]⟩
abbrev K := ZMod p
def sample : I → K := Sum.elim ![1,5,12] ![70,23,68]

structure Place where
  j : O p →+* ℂ
  g : K →+* k p
  inj : Function.Injective j
  d : D
  indep : AlgebraicIndependent ℚ d
  lifts : ∀ i, ∃ x : O p, j x=d i ∧ red p x=g (sample i)

theorem obtain_place : Nonempty Place := by
  obtain ⟨u,j,g,h,a,t⟩ := lift_data sample
  exact ⟨j,g,h,_,a,fun i => ⟨u i,rfl,t i⟩⟩

def At (s : Place) (x : ℂ) (a : K) := ∃ z, s.j z=x ∧ red p z=s.g a
namespace At
variable {s : Place} {x y : ℂ} {a b : K}

theorem zero (s : Place) : At s 0 0 := ⟨0,map_zero _, by simp⟩
theorem one (s : Place) : At s 1 1 := ⟨1,map_one _, by simp⟩
theorem nat (s : Place) (n : ℕ) : At s n n := ⟨n, by simp,by simp⟩
theorem add (h : At s x a) (u : At s y b) : At s (x+y) (a+b) := by
  obtain ⟨r,hr,t⟩ := h
  obtain ⟨q,hq,w⟩ := u
  exact ⟨r+q,by rw [map_add,hr,hq],by rw [map_add,t,w,map_add]⟩
theorem sub (h : At s x a) (u : At s y b) : At s (x-y) (a-b) := by
  obtain ⟨r,hr,t⟩ := h
  obtain ⟨q,hq,w⟩ := u
  exact ⟨r-q,by rw [map_sub,hr,hq],by rw [map_sub,t,w,map_sub]⟩
theorem neg (h : At s x a) : At s (-x) (-a) := by simpa using (zero s).sub h
theorem mul (h : At s x a) (u : At s y b) : At s (x*y) (a*b) := by
  obtain ⟨r,hr,t⟩ := h
  obtain ⟨q,hq,w⟩ := u
  exact ⟨r*q,by rw [map_mul,hr,hq],by rw [map_mul,t,w,map_mul]⟩
theorem pow (h : At s x a) (n : ℕ) : At s (x^n) (a^n) := by
  obtain ⟨r,hr,t⟩ := h
  exact ⟨r^n,by rw [map_pow,hr],by rw [map_pow,t,map_pow]⟩

theorem ne (h : At s x a) (v : a≠0) : x≠0 := by
  obtain ⟨r,hr,t⟩ := h
  intro e
  have f : r=0 := s.inj ((hr.trans e).trans (map_zero _).symm)
  apply v
  apply s.g.injective
  rw [← t,f,map_zero,map_zero]

theorem inv (h : At s x a) (v : a≠0) : At s x⁻¹ a⁻¹ := by
  obtain ⟨r,hr,t⟩ := h
  have w : IsUnit r := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    (show red p r≠0 by rw [t]; exact (map_ne_zero s.g).mpr v)
  obtain ⟨z,u⟩ := isUnit_iff_exists_inv.mp w
  exact ⟨z,by rw [← hr]; exact (eq_inv_of_mul_eq_one_right (by rw [← map_mul,u,map_one])),
    by rw [map_inv₀,← t]; exact (eq_inv_of_mul_eq_one_right (by rw [← map_mul,u,map_one]))⟩

theorem sum {α : Type} [Fintype α] {f : α → ℂ} {g : α → K}
    (h : ∀ i, At s (f i) (g i)) : At s (∑ i, f i) (∑ i, g i) := by
  choose z u v using h
  exact ⟨∑ i,z i,by simp only [map_sum,u],by simp only [map_sum,v]⟩

theorem coeff (s : Place) (a : K) : At s a.val a := by simpa using nat s a.val

end At

end SP03.Triple.Triangle

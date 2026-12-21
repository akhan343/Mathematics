module
public import SP03.JetFrameMoving
public import SP03.JetFrameReduced

/-! A prescribed place for the diagonal and the free cut parameter. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetSpot
open Matrix JetFrame
set_option maxHeartbeats 3500000

open PrimeFiber Gauge.Plane.Pole

abbrev p := 17
instance : Fact (Nat.Prime p) := ⟨by norm_num [p]⟩
abbrev K := ZMod p

structure Place where
  j : O p →+* ℂ
  g : K →+* PrimeFiber.k p
  inj : Function.Injective j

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
theorem choose_place {ι : Type} [Finite ι] {v : ι → ℂ} (h : AlgebraicIndependent ℚ v)
    (w : ι → K) : ∃ s : Place, ∀ i, At s (v i) (w i) := by
  obtain ⟨u,j,g,inj,a,l⟩ := Triple.lift_data w
  obtain ⟨f,e⟩ := conjugate a h
  exact ⟨⟨f.toRingHom.comp j,g,f.injective.comp inj⟩,fun i => ⟨u i,e i,l i⟩⟩

theorem imaginary (s : Place) : At s Complex.I 4 ∨ At s Complex.I 13 := by
  obtain ⟨e⟩ := complex_iso p
  have t : (e.symm Complex.I)^2 = -1 := by rw [← map_pow,Complex.I_sq,map_neg,map_one]
  have k : ‖e.symm Complex.I‖ ≤ 1 := by
    have q := congrArg (fun z : ℂ_[p] => ‖z‖) t
    rw [norm_pow,norm_neg,norm_one] at q
    nlinarith
  let u : O p := ⟨e.symm Complex.I,(mem_iff _).mpr k⟩
  have j : u^2 = -1 := Subtype.ext t
  have a : s.j u=Complex.I ∨ s.j u= -Complex.I := by
    rw [← sq_eq_sq_iff_eq_or_eq_neg,← map_pow,j,map_neg,map_one,Complex.I_sq]
  obtain ⟨z,r⟩ : ∃ z, s.j z=Complex.I := by
    rcases a with a|a
    · exact ⟨u,a⟩
    exact ⟨-u,by rw [map_neg,a,neg_neg]⟩
  have m : z^2 = -1 := s.inj (by rw [map_pow,r,Complex.I_sq,map_neg,map_one])
  have b : red p z=s.g 4 ∨ red p z= -s.g 4 := by
    rw [← sq_eq_sq_iff_eq_or_eq_neg,← map_pow,← map_pow,m,
      show (4:K)^2 = -1 by decide +kernel,map_neg,map_one,map_neg,map_one]
  rcases b with b|b
  · exact .inl ⟨z,r,b⟩
  exact .inr ⟨z,r,by rw [b,show (13:K) = -4 by decide +kernel,map_neg]⟩

variable {d : Idx 4 → ℂ} {u : ℂ} {V : ComplexMat 4}

theorem joint (a : AlgebraicIndependent ℚ d) (h : DiagPhase.FlowPole.FreeRay d V)
    (v : DiagPhase.FlowPole.SimpleCut d V u) :
    AlgebraicIndependent ℚ (Sum.elim d (fun _ : Unit => u)) := by
  obtain ⟨δ,r,k⟩ := moving_derivation a h v
  have w : δ u ≠ 0 := by
    intro t
    apply k
    rw [sq,Derivation.leibniz,t,smul_zero,add_zero]
  apply free_independent
  intro f
  obtain ⟨D,l⟩ := independent_free a (fun i => f (.inl i))
  refine ⟨D + ((f (.inr ()) - D u) / δ u) • δ,?_⟩
  rintro (i|⟨⟩)
  · change D (d i) + _ * δ (d i) = _
    rw [l,r,mul_zero,add_zero]
  change D u + _ * δ u = _
  rw [div_mul_cancel₀ _ w,add_sub_cancel]

#print axioms imaginary
#print axioms joint

end SP03.Series.JetSpot
end

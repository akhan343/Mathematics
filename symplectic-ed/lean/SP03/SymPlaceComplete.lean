module
public import SP03.SymPlaceOpen

/-! The projected test is exact on a nonempty principal open. One fixed integer
sample suffices for every sufficiently large prime. This does not choose the sample
or certify the rank at a specified prime. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place
open Matrix MvPolynomial PrimeFiber PrimeLift Module
set_option maxHeartbeats 1600000

variable {p n : ℕ} [Fact p.Prime] {x : Params}

theorem rank_for_any_lift (a : AlgebraicIndependent ℚ x) (odd : (8:ZMod p) ≠ 0)
    {z : Label → ZMod p} (t : PowerTest z) (rank : RankAtMost (data z) n) :
    finrank ℂ (joint x) ≤ n := by
  let := characteristic p
  let φ := ZMod.castHom (dvd_refl p) (k p)
  obtain ⟨e⟩ := complex_iso p
  obtain ⟨y,v,b⟩ := independent_lift e φ z
  obtain ⟨_,c⟩ := power_cuts t
  have g := prime_transfer e φ odd v b (family_bounded e φ v b c) rank
  have h := degree_eight a
  have l := degree_eight b
  omega

theorem common_open :
    ∃ F : BaseRing, F ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (z : Label → ZMod p),
      atParams z F ≠ 0 → (8 : ZMod p) ≠ 0 ∧ PowerTest z ∧
        ∀ x : Params, AlgebraicIndependent ℚ x → ∀ n,
          RankAtMost (data z) n ↔ finrank ℂ (joint x) ≤ n := by
  obtain ⟨f,nf,t⟩ := power_open
  obtain ⟨g,ng,s⟩ := rank_open
  refine ⟨f*g*8,mul_ne_zero (mul_ne_zero nf ng) (by norm_num),?_⟩
  intro p _ z h
  rw [map_mul,map_mul,map_ofNat,mul_ne_zero_iff,mul_ne_zero_iff] at h
  have u : IsUnit (2:ZMod p) := by
    apply isUnit_iff_ne_zero.mpr
    intro q
    apply h.2
    rw [show (8 : ZMod p) = 2*2*2 by norm_num,q,zero_mul,zero_mul]
  have a := t _ z h.1.1
  refine ⟨h.2,a,fun x b n => ⟨rank_for_any_lift b h.2 a,?_⟩⟩
  intro k
  exact (s _ z u h.1.2).mono ((field_rank b).trans k)

abbrev residue (p : ℕ) (z : Label → ℤ) := (Int.castRingHom (ZMod p)) ∘ z

theorem survive {F : BaseRing} (h : F ≠ 0) :
    ∃ z : Label → ℤ, ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N < p →
      atParams (residue p z) F ≠ 0 := by
  obtain ⟨z,w⟩ : ∃ z : Label → ℤ, eval z F ≠ 0 := by
    by_contra! e
    exact h (MvPolynomial.funext fun i => (e i).trans (map_zero _).symm)
  refine ⟨z,(eval z F).natAbs,?_⟩
  intro p _ large
  have l : atParams (residue p z) = (Int.castRingHom (ZMod p)).comp (eval z) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [atParams,eval₂Hom_C,RingHom.comp_apply,eval_C]
    intro i
    rw [atParams,eval₂Hom_X',RingHom.comp_apply,eval_X]
    rfl
  rw [l]
  change (eval z F : ZMod p) ≠ 0
  intro v
  have k₁ := Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp v)
  exact large.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr w) k₁)

theorem stable_test :
    ∃ z : Label → ℤ, ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N < p →
      (8 : ZMod p) ≠ 0 ∧ PowerTest (residue p z) ∧
        (RankAtMost (data (residue p z)) 3652 ↔ GenericCount 4 31392) := by
  obtain ⟨x,a,_,_⟩ := independent_on_open (P:=fun _ : Params => True)
    ⟨1,one_ne_zero,fun _ _ => trivial⟩
  obtain ⟨F,h,v⟩ := common_open
  obtain ⟨z,N,g⟩ := survive h
  refine ⟨z,N,?_⟩
  intro p _ large
  obtain ⟨odd,t,b⟩ := v p _ (g p large)
  exact ⟨odd,t,(b x a 3652).trans (exact_iff_joint a).symm⟩

theorem certificate_iff :
    GenericCount 4 31392 ↔ ∃ (p : ℕ) (_ : Fact p.Prime) (z : Label → ZMod p),
      (8 : ZMod p) ≠ 0 ∧ PowerTest z ∧ RankAtMost (data z) 3652 := by
  constructor
  · intro a
    obtain ⟨z,N,g⟩ := stable_test
    obtain ⟨p,t,h⟩ := Nat.exists_infinite_primes (N+1)
    let : Fact p.Prime := ⟨h⟩
    obtain ⟨odd,s,b⟩ := g p t
    exact ⟨p,inferInstance,_,odd,s,b.mpr a⟩
  rintro ⟨p,h,z,odd,s,b⟩
  exact power_finish odd s b

#print axioms common_open
#print axioms stable_test
#print axioms certificate_iff

end SP03.SymmetricCut.Place
end

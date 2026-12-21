module
public import SP03.PrimeRaw

/-! A single integer datum works at every sufficiently large prime, with
fixed integral boundary identities. The finite rank test both suffices
and is eventually attainable in every symplectic rank. -/
@[expose] public section
noncomputable section
namespace SP03.PrimeFiber
open Matrix PrimeLift MvPolynomial
variable {m : ℕ} {K : Type} [Field K]


open Window Module
variable {p n : ℕ}

theorem good_integer (m : ℕ) : ∃ U : Mat m ℤ, ∃ q : Entry m → Relation m, ∃ N,
    ∀ p : ℕ, ∀ [Fact p.Prime], N < p →
      BoundaryTest (reduce p U) q ∧ UnitJac (reduce p U) := by
  obtain ⟨F,h,q,t⟩ := integral_open m
  obtain ⟨x,z⟩ : ∃ x : Entry m → ℤ, eval x F ≠ 0 := by
    by_contra! e
    exact h (MvPolynomial.funext fun i => (e i).trans (map_zero _).symm)
  let U : Mat m ℤ := of fun i j => x (i,j)
  refine ⟨U,q,(eval x F).natAbs,?_⟩
  intro p hp large
  let f := (Int.castRingHom (ZMod p)).comp (eval x)
  have w : f F ≠ 0 := by
    change (eval x F : ZMod p) ≠ 0
    intro v
    have k₁ := Int.ofNat_dvd_left.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp v)
    exact large.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr z) k₁)
  have a : f.mapMatrix (universal m)=reduce p U := by
    ext i j
    exact congrArg (Int.castRingHom (ZMod p)) (eval_X (f:=x) (i,j))
  rw [← a]
  exact t _ f w

theorem stable_dimension (m : ℕ) : ∃ U : Mat m ℤ, ∃ q : Entry m → Relation m, ∃ N,
    ∀ p : ℕ, ∀ [Fact p.Prime], N < p →
      BoundaryTest (reduce p U) q ∧ UnitJac (reduce p U) ∧
      Module.Finite (ZMod p) (AlgebraAt (reduce p U)) ∧
      finrank (ZMod p) (AlgebraAt (reduce p U)) = edDegree m := by
  obtain ⟨U,q,N,g⟩ := good_integer m
  refine ⟨U,q,N,fun p h a => ?_⟩
  obtain ⟨c,j⟩ := g p a
  have r := (generic_iff_degree.mp (finite_test (p:=p) c.cuts j)).symm
  exact ⟨c,j,Module.finite_of_finrank_pos (r.symm ▸ (degree_bounds m).1),r⟩

def Check (U : Mat m (ZMod p)) [Fact p.Prime] (q : Entry m → Relation m) (d h n : ℕ) : Prop :=
  BoundaryTest U q ∧ UnitJac U ∧ increment (equations U) (d+1) h = n ∧
    increment (equations U) d (h+1) = n

theorem check_sound [Fact p.Prime] {U : Mat m (ZMod p)} {q : Entry m → Relation m}
    {d h : ℕ} (t : Check U q d h n) : GenericCount m n :=
  rank_test (p:=p) t.1.cuts t.2.1 t.2.2.1 t.2.2.2

theorem check_eventual (m : ℕ) : ∃ U : Mat m ℤ, ∃ q : Entry m → Relation m, ∃ N,
    ∀ p : ℕ, ∀ [Fact p.Prime], N < p →
      ∃ d₀, ∀ d ≥ d₀, ∃ h₀, ∀ h ≥ h₀, Check (reduce p U) q d h (edDegree m) := by
  obtain ⟨U,q,N,g⟩ := stable_dimension m
  refine ⟨U,q,N,fun p _ a => ?_⟩
  obtain ⟨c,j,b,r⟩ := g p a
  let : Module.Finite (ZMod p) (Certificate.Alg (equations (reduce p U))) := b
  obtain ⟨d₀,t⟩ := terminates (equations (reduce p U))
  refine ⟨d₀,fun d s => ?_⟩
  obtain ⟨l,h₀,w⟩ := t d s
  refine ⟨h₀,fun h u => ?_⟩
  have e := (sound l (w h u)).2.symm.trans r
  exact ⟨c,j,(w h u).trans e,e⟩

def HasCertificate (m n : ℕ) : Prop :=
  ∃ p : ℕ, ∃ _ : Fact p.Prime, ∃ U : Mat m (ZMod p), ∃ q : Entry m → Relation m,
    ∃ d h, Check U q d h n

theorem certificate_iff (m n : ℕ) : GenericCount m n ↔ HasCertificate m n := by
  constructor
  · intro c
    rw [← generic_iff_degree.mp c]
    obtain ⟨U,q,N,g⟩ := check_eventual m
    obtain ⟨p,e,r⟩ := Nat.exists_infinite_primes (N+1)
    have f : Fact p.Prime := ⟨r⟩
    obtain ⟨d,a⟩ := g p e
    obtain ⟨h,b⟩ := a d le_rfl
    exact ⟨p,f,reduce p U,q,d,h,b h le_rfl⟩
  · rintro ⟨p,f,U,q,d,h,t⟩
    exact check_sound t

theorem counterexample_iff :
    (¬ ∀ m, 1 ≤ m → GenericCount m (prediction m)) ↔
      ∃ m, 1 ≤ m ∧ ∃ n, n ≠ prediction m ∧ HasCertificate m n := by
  constructor
  · intro h
    push Not at h
    obtain ⟨m,u,c⟩ := h
    exact ⟨m,u,edDegree m,fun e => c (generic_iff_degree.mpr e),
      (certificate_iff _ _).mp (generic_iff_degree.mpr rfl)⟩
  · rintro ⟨m,u,n,w,c⟩ h
    exact w (generic_unique ((certificate_iff m n).mpr c) (h m u))

end SP03.PrimeFiber

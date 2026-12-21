module
public import SP03.PrimeTransfer
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Algebra.AlgebraicCard

/-! A characteristic-zero algebraically closed field with a rank-one
place above p. Every nonempty principal open of data meets every
prescribed residue class. The field identification is purely algebraic. -/
@[expose] public section
noncomputable section
namespace SP03.PrimeFiber
open Matrix PrimeLift
variable {m p : ℕ} [Fact p.Prime]

open Cardinal Filter Topology

theorem complex_iso (p : ℕ) [Fact p.Prime] : Nonempty (ℂ_[p] ≃+* ℂ) := by
  obtain ⟨f,h⟩ := integral_embedding p
  let j : ℚ_[p] →+* ℂ := IsFractionRing.lift h
  have base : #(ℚ_[p]) ≤ 𝔠 := (mk_le_of_injective j.injective).trans_eq mk_complex
  have alg : #(PadicAlgCl p) ≤ 𝔠 := by
    let k (x : PadicAlgCl p) : {x : PadicAlgCl p // IsAlgebraic ℚ_[p] x} :=
      ⟨x, Algebra.IsAlgebraic.isAlgebraic x⟩
    exact (mk_le_of_injective (f:=k) (fun _ _ e => congrArg Subtype.val e)).trans
      ((Algebraic.cardinalMk_of_infinite _ _).le.trans base)
  have approx (x : ℂ_[p]) : ∃ y : ℕ → PadicAlgCl p,
      Tendsto (fun n => (y n : ℂ_[p])) atTop (𝓝 x) := by
    obtain ⟨z,r,t⟩ := mem_closure_iff_seq_limit.mp
      (UniformSpace.Completion.denseRange_coe (α:=PadicAlgCl p) x)
    choose y e using r
    exact ⟨y,by simpa only [e] using t⟩
  choose a b using approx
  have inj : Function.Injective a := by
    intro x y e
    have u := b x
    rw [e] at u
    exact tendsto_nhds_unique u (b y)
  have up := mk_le_of_injective inj
  rw [← Cardinal.power_def,mk_nat] at up
  have eq := le_antisymm (up.trans ((Cardinal.power_le_power_right alg).trans_eq
    continuum_power_aleph0)) (continuum_le_cardinal_of_nontriviallyNormedField ℂ_[p])
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero (eq ▸ aleph0_lt_continuum)
    (Cardinal.eq.mp (eq.trans mk_complex.symm))

abbrev O (p : ℕ) [Fact p.Prime] := ↥(𝓞_ℂ_[p])
abbrev k (p : ℕ) [Fact p.Prime] := IsLocalRing.ResidueField (O p)
abbrev inc (p : ℕ) [Fact p.Prime] : O p →+* ℂ_[p] := (𝓞_ℂ_[p]).subtype
abbrev red (p : ℕ) [Fact p.Prime] : O p →+* k p := IsLocalRing.residue _

theorem coe_val (x : ℂ_[p]) : (↑(Valued.v x) : ℝ) = ‖x‖ := by
  rw [PadicComplex.norm_eq_norm,Valuation.norm_def]
  exact congrArg (fun z : NNReal => (z:ℝ)) (Valuation.embedding_restrict Valued.v x).symm

theorem mem_iff (x : ℂ_[p]) : x ∈ 𝓞_ℂ_[p] ↔ ‖x‖ ≤ 1 := by
  rw [← coe_val]
  exact NNReal.coe_le_coe.symm

theorem small (x : O p) : red p x = 0 ↔ ‖inc p x‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff,← coe_val]
  refine (Valuation.mem_maximalIdeal_iff _ (PadicComplex.valued p).v (a:=x)).trans ?_
  exact NNReal.coe_lt_coe.symm

theorem bound (x : O p) : ‖inc p x‖ ≤ 1 := (mem_iff _).mp x.property

theorem red_p (p : ℕ) [h : Fact p.Prime] : (p:k p) = 0 := by
  rw [← map_natCast (red p), small, map_natCast, ← coe_val, PadicComplex.valuation_p]
  simp only [NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_one]
  exact div_lt_self one_pos (by exact_mod_cast h.out.one_lt)
omit [Fact p.Prime] in
theorem map_roots {L : Type} [Field L] (e : L ≃+* ℂ) (U : Mat m L) :
    Nonempty ({X // eqs U X = 0} ≃ {X // critical (e.toRingHom.mapMatrix U) X}) := by
  have t (X : Mat m L) : eqs U X = 0 ↔ critical (e.toRingHom.mapMatrix U)
      (e.toRingHom.mapMatrix X) := by
    refine Iff.trans ?_ (full_zero (flat (e.toRingHom.mapMatrix U)) (flat (e.toRingHom.mapMatrix X)))
    change _ ↔ flat (eqs (e.toRingHom.mapMatrix U) (e.toRingHom.mapMatrix X)) = 0
    rw [← eqs_map]
    exact ⟨fun h => by rw [h,map_zero]; rfl,
      fun h => Matrix.map_injective e.injective
        ((congrArg matrixOf h).trans (map_zero e.toRingHom.mapMatrix).symm)⟩
  exact ⟨Equiv.subtypeEquiv
    (Equiv.mk e.toRingHom.mapMatrix e.symm.toRingHom.mapMatrix
      (fun X => Matrix.ext fun i j => e.symm_apply_apply _)
      (fun X => Matrix.ext fun i j => e.apply_symm_apply _)) t⟩

theorem generic_lift (u : Mat m (k p)) :
    ∃ U : Mat m (O p), (red p).mapMatrix U = u ∧
      Nonempty ({X // eqs ((inc p).mapMatrix U) X = 0} ≃ Fin (edDegree m)) := by
  obtain ⟨e⟩ := complex_iso p
  obtain ⟨P,⟨v,hv⟩,h⟩ := generic_iff_degree.mpr (rfl : edDegree m = _)
  choose a ha using fun i : Entry m => IsLocalRing.residue_surjective (u i.1 i.2)
  let z (i : Entry m) (n : ℕ) := a i + (p:O p) * n
  let j := e.toRingHom.comp (inc p)
  have inj (i : Entry m) : Function.Injective (j ∘ z i) := by
    intro b c s
    have q := e.injective s
    have r := (show Function.Injective (inc p) from Subtype.val_injective) q
    exact Nat.cast_injective (R:=O p)
      (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) (add_left_cancel r))
  by_contra! fail
  apply hv
  suffices P = 0 by rw [this,map_zero]
  apply MvPolynomial.funext_set (fun i => Set.range (j ∘ z i))
    (fun i => Set.infinite_range_of_injective (inj i))
  intro x hx
  rw [map_zero]
  by_contra ne
  choose n hn using fun i => hx i trivial
  let U : Mat m (O p) := of fun i l => z (i,l) (n (i,l))
  have g : (red p).mapMatrix U = u := by
    ext i l
    change red p (a (i,l) + (p:O p)*_) = _
    rw [map_add,map_mul,map_natCast,red_p,zero_mul,add_zero]
    exact ha (i,l)
  obtain ⟨w⟩ := map_roots e ((inc p).mapMatrix U)
  have a' : flat (e.toRingHom.mapMatrix ((inc p).mapMatrix U)) = x := funext hn
  obtain ⟨b⟩ := h _ (show MvPolynomial.eval (flat _) P ≠ 0 by rwa [a'])
  exact (fail U g).false (w.trans b)

end SP03.PrimeFiber

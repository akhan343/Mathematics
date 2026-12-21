module
public import SP03.CentralPolynomials

/-! The unscaled central counts hold simultaneously on a principal open. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open MvPolynomial
variable {m n r : ℕ} {U : ComplexMat m}

abbrev Sample (m n : ℕ) := (Fin n × Entry m) ⊕ Aux (Entry m) n
abbrev Joint (m n : ℕ) := Entry m ⊕ Sample m n

def position (m : ℕ) (i : Fin n) (k : Entry m) : Joint m n := .inr (.inr (.inl (i,k)))
def dualPos (m : ℕ) (i : Fin n) (k : Entry m) : Joint m n := .inr (.inl (i,k))
def linearSep (m : ℕ) (i j : Fin n) : MvPolynomial (Joint m n) ℂ :=
  ∑ k : Entry m, X (.inr (.inr (.inr (i,j,k)))) * (X (position m i k) - X (position m j k))

def sampleTest (m n r : ℕ) (v : Joint m n → ℂ) :=
  (∀ i : Fin n, rankTest r (matrixOf (v ∘ Sum.inl))
    (matrixOf (v ∘ position m i)) (matrixOf (v ∘ dualPos m i))) ∧
  ∀ p : {p : Fin n × Fin n // p.1 ≠ p.2}, eval v (linearSep m p.val.1 p.val.2-1)=0

theorem sample_equations (m n r : ℕ) : byEquations (sampleTest m n r) := by
  unfold sampleTest
  exact (byEquations.all fun i => rank_byEquations Sum.inl (position m i) (dualPos m i) r).and
    (byEquations.all fun p => byEquations.zero (linearSep m p.val.1 p.val.2-1))

theorem sample_iff (u : Coords m) (r n : ℕ) :
    Nonempty (Fin n ↪ Centre (matrixOf u) r) ↔
       ∃ v : Sample m n → ℂ, sampleTest m n r (Sum.elim u v) := by
  classical
  constructor
  · rintro ⟨e⟩
    let x (i : Fin n) := flat (e i).val
    choose D d using fun i => (exact_rank (e i).val r).mp (e i).property.2
    have diff (i j : Fin n) : ∃ b : Entry m → ℂ, i ≠ j → ∑ k, b k*(x i k-x j k)=1 := by
      by_cases h : i=j
      · exact ⟨0,fun t => (t h).elim⟩
      have z : x i ≠ x j := fun k => h (e.injective (Subtype.ext (congrArg matrixOf k)))
      obtain ⟨k,l⟩ := Function.ne_iff.mp z
      refine ⟨fun t => if t=k then (x i k-x j k)⁻¹ else 0,fun _ => ?_⟩
      simp [ite_mul,inv_mul_cancel₀ (sub_ne_zero.mpr l)]
    choose b h using diff
    let v : Sample m n → ℂ := Sum.elim (fun p => flat (D p.1) p.2)
      (Sum.elim (fun p => x p.1 p.2) (fun p => b p.1 p.2.1 p.2.2))
    refine ⟨v,fun i => ⟨(e i).property.1,d i⟩,?_⟩
    rintro ⟨⟨i,j⟩,p⟩
    simpa only [linearSep,position,v,map_sum,map_mul,map_sub,map_one,eval_X,
      Sum.elim_inr,Sum.elim_inl,sub_eq_zero] using h i j p
  · rintro ⟨v,w,b⟩
    let x (i : Fin n) (k : Entry m) := v (.inr (.inl (i,k)))
    let f (i) : Centre (matrixOf u) r :=
      ⟨matrixOf (x i),(w i).1,(exact_rank _ _).mpr ⟨_,(w i).2⟩⟩
    refine ⟨f,?_⟩
    intro i j e
    by_contra t
    have k := b ⟨(i,j),t⟩
    simp only [linearSep,position,map_sub,map_one,map_sum,map_mul,eval_X,Sum.elim_inr,sub_eq_zero] at k
    change (∑ l, v (.inr (.inr (i,j,l))) * (x i l-x j l))=1 at k
    have y : x i=x j := congrArg (fun s => flat s.val) e
    simp [y] at k

theorem centre_threshold (m r n : ℕ) : OnOpen fun u : Coords m =>
    Nonempty (Fin n ↪ Centre (matrixOf u) r) ↔ n ≤ centreCount m r := by
  have h := generic_projection (σ:=Entry m) (τ:=Sample m n) (equationsOn (sampleTest m n r))
  obtain ⟨v,a,_,k⟩ := independent_on_open h
  have f (u : Coords m) : Nonempty (Fin n ↪ Centre (matrixOf u) r) ↔
      ∃ w : Sample m n → ℂ, ∀ p ∈ equationsOn (sampleTest m n r), eval (Sum.elim u w) p=0 := by
    rw [sample_iff]
    exact exists_congr fun _ => ⟨fun t _ s => s _ t,sample_equations _ _ _ _⟩
  obtain ⟨e⟩ := centre_spec (U:=matrixOf v) a r
  refine h.mono fun u t => ((f u).trans t).trans (((f v).trans k).symm.trans ?_)
  constructor
  · rintro ⟨y⟩
    simpa using Fintype.card_le_of_injective (e ∘ y) (e.injective.comp y.injective)
  · exact fun l => ⟨(Fin.castLEEmb l).trans e.symm.toEmbedding⟩

theorem centre_generic (m r : ℕ) : OnOpen fun u : Coords m =>
    Nonempty (Centre (matrixOf u) r ≃ Fin (centreCount m r)) := by
  classical
  let n := centreCount m r
  refine ((centre_threshold m r n).and (centre_threshold m r (n+1))).mono fun u h => ?_
  obtain ⟨f⟩ := h.1.mpr le_rfl
  have g : Function.Surjective f := by
    intro x
    by_contra e
    let y : Fin (n+1) → Centre (matrixOf u) r := Fin.cons (α:=fun _ => Centre (matrixOf u) r) x f
    apply Nat.not_succ_le_self n (h.2.mp ⟨y,?_⟩)
    intro i j t
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [y,f.injective.eq_iff] at *
    · exact (e _ t.symm).elim
    · exact (e _ t).elim
    · exact t
  exact ⟨(Equiv.ofBijective f ⟨f.injective,g⟩).symm⟩

theorem centres_open (m k : ℕ) : OnOpen fun u : Coords m =>
    ∀ r ≤ k, Nonempty (Centre (matrixOf u) r ≃ Fin (centreCount m r)) := by
  induction k with
  | zero => exact (centre_generic m 0).mono fun _ h r l => (Nat.eq_zero_of_le_zero l).symm ▸ h
  | succ k ih =>
    refine (ih.and (centre_generic m (k+1))).mono fun _ h r l => ?_
    rcases l.eq_or_lt with e|e
    · exact e.symm ▸ h.2
    · exact h.1 r (Nat.le_of_lt_succ e)

theorem weighted_generic (m : ℕ) : OnOpen fun u : Coords m =>
    (∀ r ≤ m, Nonempty (Centre (matrixOf u) r ≃ Fin (centreCount m r))) ∧
    Nonempty ({X // critical (matrixOf u) X} ≃
      Fin (∑ r : Fin (m+1), 2^(m-r.val)*Nat.card (Centre (matrixOf u) r.val))) := by
  refine ((centres_open m m).and (generic_iff_open.mp (degree_spec m))).mono fun u h => ?_
  have b : edDegree m=∑ r : Fin (m+1), 2^(m-r.val)*Nat.card (Centre (matrixOf u) r.val) := by
    rw [degree_centre]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨e⟩ := h.1 i.val (Nat.le_of_lt_succ i.isLt)
    rw [Nat.card_congr e,Nat.card_fin]
  rw [← b]
  exact ⟨h.1,⟨(fullEquiv u).symm.trans h.2.some⟩⟩
end SP03.Series
end

module
public import SP03.SteinGraph

/-! The Stein quotient over the field of 3m² independent parameters. -/
@[expose] public section
noncomputable section
namespace SP03.Stein
open Matrix
variable {m : ℕ}

open MvPolynomial Module
abbrev Parameters (m : ℕ) := MvPolynomial (Triple m) ℚ
abbrev Base (m : ℕ) := FractionRing (Parameters m)

def variableAt (m : ℕ) (i : Triple m) : Base m :=
  algebraMap (Parameters m) (Base m) (X i)
def bs (m : ℕ) := slices (variableAt m) Sum.inl
def cs (m : ℕ) := slices (variableAt m) (Sum.inr ∘ Sum.inl)
def ds (m : ℕ) := slices (variableAt m) (Sum.inr ∘ Sum.inr)
def symbolic (m : ℕ) := rows (bs m) (cs m) (ds m)
abbrev ideal (m : ℕ) := Ideal.span (Set.range (symbolic m))
abbrev RingOf (m : ℕ) := MvPolynomial (Slot m) (Base m) ⧸ ideal m

theorem independent_blocks (m : ℕ) : ∃ b c d : Sq m, Independent b c d := by
  obtain ⟨u,a,_⟩ := independent_on_open (σ:=Triple m) (P:=fun _ => True)
    ⟨1,one_ne_zero,fun _ _ => trivial⟩
  refine ⟨slices u Sum.inl,slices u (Sum.inr ∘ Sum.inl),slices u (Sum.inr ∘ Sum.inr),?_⟩
  have t : entries (slices u Sum.inl) (slices u (Sum.inr ∘ Sum.inl)) (slices u (Sum.inr ∘ Sum.inr))=u :=
    funext fun i => by rcases i with _|_|_ <;> rfl
  rwa [Independent,t]

theorem embed {b c d : Sq m} (a : Independent b c d) :
    ∃ f : Base m →+* ℂ, ∀ i, f (variableAt m i)=entries b c d i := by
  have k : Function.Injective (aeval (R:=ℚ) (entries b c d)).toRingHom := a
  refine ⟨IsFractionRing.lift k,fun i => ?_⟩
  rw [variableAt,IsFractionRing.lift_algebraMap]
  exact aeval_X _ _

theorem specialized {b c d : Sq m} {f : Base m →+* ℂ}
    (k : ∀ i, f (variableAt m i)=entries b c d i) :
    (fun i => MvPolynomial.map f (symbolic m i))=rows b c d := by
  have u : (bs m).map f=b := Matrix.ext fun i j => k (.inl (i,j))
  have v : (cs m).map f=c := Matrix.ext fun i j => k (.inr (.inl (i,j)))
  have w : (ds m).map f=d := Matrix.ext fun i j => k (.inr (.inr (i,j)))
  rw [symbolic,map_rows,u,v,w]

theorem symbolic_dimension (m : ℕ) : finrank (Base m) (RingOf m)=edDegree m := by
  obtain ⟨b,c,d,a⟩ := independent_blocks m
  obtain ⟨f,k⟩ := embed a
  let := f.toAlgebra
  have t := extend_dimension (symbolic m)
  rw [RingHom.algebraMap_toAlgebra,specialized k,dimension a] at t
  exact t

theorem finite_symbolic (m : ℕ) : Module.Finite (Base m) (RingOf m) :=
  Module.finite_of_finrank_pos (by rw [symbolic_dimension]; exact (degree_bounds m).1)

theorem symbolic_iff (m n : ℕ) :
    GenericCount m n ↔ finrank (Base m) (RingOf m) = n := by
  rw [symbolic_dimension,generic_iff_degree]

theorem rank_four_quotient :
    Fintype.card (Slot 4)=17 ∧ Fintype.card (Triple 4)=48 ∧
    (GenericCount 4 31392 ↔ finrank (Base 4) (RingOf 4)=31392) :=
  ⟨by simp [Slot,Cell],by simp [Triple,Cell],symbolic_iff _ _⟩

end SP03.Stein

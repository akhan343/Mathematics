module
public import SP03.PrimeGeometry

/-! Integral identities on the homogenized incidence graph exclude escaping
solutions. The restriction t=0 is a test over the residue field alone. -/
@[expose] public section
noncomputable section
namespace SP03.PrimeFiber
open Matrix PrimeLift
variable {m p : ℕ} [Fact p.Prime]


abbrev Vars (m : ℕ) := Entry m ⊕ Option (Entry m)
abbrev Relation (m : ℕ) := MvPolynomial (Vars m) ℤ
variable {R S : Type} [CommRing R] [CommRing S]

def point (U : Mat m R) (t : R) (X : Mat m R) : Vars m → R
  | .inl i => U i.1 i.2
  | .inr none => t
  | .inr (some i) => X i.1 i.2

def test (q : Relation m) (U : Mat m R) (t : R) (X : Mat m R) :=
  MvPolynomial.eval₂ (Int.castRingHom R) (point U t X) q

theorem test_map (q : Relation m) (f : R →+* S) (U : Mat m R) (t : R) (X : Mat m R) :
    f (test q U t X) = test q (f.mapMatrix U) (f t) (f.mapMatrix X) := by
  unfold test
  induction q using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.eval₂_C,MvPolynomial.eval₂_C]; exact map_intCast f c
  | add a b ha hb => rw [MvPolynomial.eval₂_add,map_add,ha,hb,MvPolynomial.eval₂_add]
  | mul_X a i h =>
    rw [MvPolynomial.eval₂_mul,map_mul,h,MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X,
      MvPolynomial.eval₂_X]
    rcases i with i|(_|i) <;> rfl

def Valid (q : Relation m) : Prop :=
  ∀ U X : ComplexMat m, critical U X → ∀ t : ℂ, t ≠ 0 → test q U t (t • X) = 0

def Boundary (u Y : Mat m R) : Prop := ∀ q : Relation m, Valid q → test q u 0 Y = 0
def Clear (u : Mat m R) : Prop := ∀ Y, Boundary u Y → Y = 0

theorem on_graph {U H : Mat m (O p)} {t : O p} (ne : t ≠ 0)
    {X : Mat m ℂ_[p]} (e : eqs ((inc p).mapMatrix U) X = 0)
    (l : (inc p).mapMatrix H = inc p t • X)
    {q : Relation m} (v : Valid q) : test q U t H = 0 := by
  obtain ⟨j⟩ := complex_iso p
  let f := j.toRingHom.comp (inc p)
  have inj : Function.Injective f := j.injective.comp Subtype.val_injective
  have c : critical (f.mapMatrix U) (j.toRingHom.mapMatrix X) := by
    apply (full_zero (flat (f.mapMatrix U)) (flat (j.toRingHom.mapMatrix X))).mp
    change flat (eqs (j.toRingHom.mapMatrix ((inc p).mapMatrix U)) (j.toRingHom.mapMatrix X))=0
    rw [← eqs_map,e,map_zero]
    rfl
  have k₁ : f.mapMatrix H = f t • j.toRingHom.mapMatrix X :=
    (congrArg j.toRingHom.mapMatrix l).trans (scale_map _ _ _)
  apply inj
  rw [test_map,k₁,map_zero]
  exact v _ _ c _ ((map_ne_zero_iff f inj).mpr ne)

theorem limit_at_infinity {U H : Mat m (O p)} {t : O p} (ne : t ≠ 0)
    (z : red p t = 0) {X : Mat m ℂ_[p]} (e : eqs ((inc p).mapMatrix U) X = 0)
    (l : (inc p).mapMatrix H = inc p t • X) :
    Boundary ((red p).mapMatrix U) ((red p).mapMatrix H) := by
  intro q v
  rw [← z,← test_map,on_graph ne e l v,map_zero,z]

theorem no_escape {U : Mat m (O p)} (free : Clear ((red p).mapMatrix U))
    {X : Mat m ℂ_[p]} (e : eqs ((inc p).mapMatrix U) X = 0) :
    ∃ A : Mat m (O p), (inc p).mapMatrix A = X := by
  by_cases zero : X = 0
  · exact ⟨0,(map_zero _).trans zero.symm⟩
  obtain ⟨i,j,H,z,w,h⟩ := normalize zero
  by_cases b : ‖X i j‖ ≤ 1
  · let t : O p := ⟨X i j,(mem_iff _).mpr b⟩
    exact ⟨t • H,(scale_map _ _ _).trans h.symm⟩
  have a : ‖(X i j)⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (lt_of_not_ge b)
  let t : O p := ⟨(X i j)⁻¹,(mem_iff _).mpr a.le⟩
  have tn : t ≠ 0 := fun g => inv_ne_zero z (congrArg (inc p) g)
  have r : (inc p).mapMatrix H = inc p t • X := by
    change _ = (X i j)⁻¹ • X
    conv => rhs; arg 2; rw [h]
    rw [inv_smul_smul₀ z]
  have q := free _ (limit_at_infinity tn ((small _).mpr a) e r)
  have y : red p (H i j) = 0 := congrArg (fun M : Mat m (k p) => M i j) q
  rw [w,map_one] at y
  exact (one_ne_zero y).elim

end SP03.PrimeFiber

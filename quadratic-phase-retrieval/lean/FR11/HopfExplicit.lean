module
public import FR11.HopfSharp
public import FR11.HopfInterpolation

/-!
# Explicit quaternionic families in every dimension divisible by four

Use the lacunary series as real coordinates of the quaternionic rows.
An arbitrary integer shift of each coordinate, fixed in advance, is allowed.
-/

@[expose] public section
noncomputable section
namespace FR11.Hopf.Generic

variable {n k r : ℕ}

def rowIndex (n k r : ℕ) : Indices n k r ≃ Fin ((k+r)*(n*4)) :=
  (Equiv.prodCongr finSumFinEquiv finProdFinEquiv).trans finProdFinEquiv

def rowsA (n k r : ℕ) (b : Fin ((k+r)*(n*4)) → ℤ) : Fin k → Vec n :=
  fun i j => System.coord.symm (fun t => Digits.point b (rowIndex n k r (.inl i,j,t)))

def rowsD (n k r : ℕ) (b : Fin ((k+r)*(n*4)) → ℤ) : Fin r → Vec n :=
  fun i j => System.coord.symm (fun t => Digits.point b (rowIndex n k r (.inr i,j,t)))

theorem explicit_independent (n k r : ℕ) (b : Fin ((k+r)*(n*4)) → ℤ) :
    AlgebraicIndependent ℚ (parameters (rowsA n k r b) (rowsD n k r b)) := by
  have he : parameters (rowsA n k r b) (rowsD n k r b) = Digits.point b ∘ rowIndex n k r := by
    funext i
    rcases i with ⟨i|i,j,t⟩ <;> simp [parameters,rowsA,rowsD]
  rw [he]
  exact (Digits.independent_point b).comp _ (rowIndex n k r).injective

def input (n : ℕ) : (Fin (4*n) → ℝ) →ₗ[ℝ] Vec n where
  toFun X j := System.coord.symm (fun c => X (finProdFinEquiv (c,j)))
  map_add' X Y := by
    funext j
    exact System.coord.symm.map_add (fun c => X (finProdFinEquiv (c,j)))
      (fun c => Y (finProdFinEquiv (c,j)))
  map_smul' a X := by
    funext j
    exact System.coord.symm.map_smul a (fun c => X (finProdFinEquiv (c,j)))

theorem input_injective (n : ℕ) : Function.Injective (input n) := by
  intro X Y he
  funext i
  obtain ⟨⟨c,j⟩,rfl⟩ := (finProdFinEquiv (m := 4) (n := n)).surjective i
  exact congrFun (System.coord.symm.injective (congrFun he j)) c

def explicit (n k r : ℕ) (b : Fin ((k+r)*(n*4)) → ℤ) : Family ℝ (4*n) (3*k+r) :=
  family (rowsA n k r b) (rowsD n k r b) (input n)

theorem explicit_hermitian (n k r : ℕ) (b : Fin ((k+r)*(n*4)) → ℤ) :
    ∀ j, (explicit n k r b j).IsHermitian := hermitian _ _ _

theorem explicit_retrieves (n k r : ℕ) (b : Fin ((k+r)*(n*4)) → ℤ)
    (hn : 2 ≤ n) (hk : 2*n ≤ k) (hr : 8*n-4 ≤ 3*k+r) :
    Retrieves (explicit n k r b) :=
  retrieves _ _ _ (input_injective n) hn hk hr (explicit_independent n k r b)

theorem explicit_specialization (n : ℕ) (hn : 2 ≤ n) :
    Retrieves (explicit n (2*n) (2*n-4) 0) :=
  explicit_retrieves _ _ _ _ hn le_rfl (by omega)

#print axioms explicit_independent
#print axioms explicit_hermitian
#print axioms explicit_retrieves
#print axioms explicit_specialization

end FR11.Hopf.Generic

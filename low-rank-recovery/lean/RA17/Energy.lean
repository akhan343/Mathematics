import RA17.Grid

/-! One and the same expression over ℤ[X], ℝ and ℚ, with an executable
enumeration of ordered subsets. -/
namespace RA17
open MvPolynomial

@[instance_reducible] def enums (k d : ℕ) : Fintype (Fin k ↪ Fin d) :=
  Fintype.ofEquiv {f : Fin k → Fin d // Function.Injective f}
    ⟨fun f => ⟨f.1,f.2⟩,fun e => ⟨e,e.injective⟩,fun _ => rfl,fun _ => rfl⟩

def picks (k d : ℕ) : Finset (Fin k ↪ Fin d) := @Finset.univ _ (enums k d)

theorem picks_univ (k d : ℕ) : picks k d = Finset.univ := by
  unfold picks
  rw [Subsingleton.elim (enums k d) (inferInstance : Fintype (Fin k ↪ Fin d))]

variable {d m r : ℕ} {R T : Type} [CommRing R] [CommRing T]

def energy (r : ℕ) (a : Probe d m → R) (x : Entry d → R) : R :=
  ((∑ i, (x i)^2)-1)^2 + (∑ i : Fin m, (∑ j : Fin d, ∑ k : Fin d, a (i,j,k) * x (j,k))^2) +
    ∑ I ∈ picks (2*r+1) d, ∑ J ∈ picks (2*r+1) d,
      (Matrix.of fun i j => x (I i, J j)).det ^ 2

theorem map_energy (f : R →+* T) (r : ℕ) (a : Probe d m → R) (x : Entry d → R) :
    f (energy r a x) = energy r (f ∘ a) (f ∘ x) := by
  simp only [energy, map_add, map_sub, map_one, map_pow, map_sum, map_mul, RingHom.map_det]
  rfl

theorem uniform_energy (a : Probe d m → ℝ) :
    Uniform r (unflatten a) ↔ ∀ x : Entry d → ℝ, Box x → 0 < energy r a x := by
  rw [uniform_box]
  simp only [energy, measure_sum, picks_univ]
  rfl

noncomputable def residual (d r m : ℕ) : MvPolynomial (Probe d m ⊕ Entry d) ℤ :=
  energy r (fun i => X (.inl i)) (fun j => X (.inr j))

theorem score_residual (r : ℕ) (a : Probe d m → ℝ) (x : Entry d → ℝ) :
    score (residual d r m) a x = energy r a x := by
  change eval₂Hom (Int.castRingHom ℝ) (Sum.elim a x) (energy r _ _) = _
  rw [map_energy]
  simp [Function.comp_def]

theorem achievable_wins : Achievable d r m ↔ Wins (residual d r m) 0 := by
  rw [achievable_box]
  simp only [Wins,uniform_energy,score_residual]

def degreeCap (r : ℕ) := 4 + (2*r+1)*2

def massCap (d r m : ℕ) :=
  let k := 2*r+1
  (d*d+1)^2 + m*(d*d)^2 + d.descFactorial k * (d.descFactorial k * (k.factorial^2))

set_option maxHeartbeats 250000 in
theorem residual_budget (d r m : ℕ) :
    Budget (degreeCap r) (massCap d r m) (residual d r m) := by
  let k := 2*r+1
  let a : Probe d m → MvPolynomial (Probe d m ⊕ Entry d) ℤ := fun i => X (.inl i)
  let x : Entry d → MvPolynomial (Probe d m ⊕ Entry d) ℤ := fun j => X (.inr j)
  have HX (i : Entry d) : Budget 1 1 (x i) := Budget.var (Sum.inr i : Probe d m ⊕ Entry d)
  have HA (i : Probe d m) : Budget 1 1 (a i) := Budget.var (Sum.inl i : Probe d m ⊕ Entry d)
  have h1 : Budget 4 ((d*d+1)^2) (((∑ i, (x i)^2)-1)^2) := by
    have hx := Budget.sum Finset.univ (fun i => (x i)^2) (fun i => (HX i).square)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_one] at hx
    rw [sub_eq_add_neg, sq (d*d+1)]
    exact (hx.add (Budget.one.neg.mono (Nat.zero_le 2) le_rfl)).square
  have h2 : Budget 4 (m*(d*d)^2) (∑ i : Fin m, (∑ j : Fin d, ∑ l : Fin d,
      a (i,j,l)*x (j,l))^2) := by
    have hj (i : Fin m) (j : Fin d) := Budget.sum Finset.univ
      (fun l : Fin d => a (i,j,l)*x (j,l))
      (fun l => (HA (i,j,l)).mul (HX (j,l)))
    simpa only [Finset.card_univ, Fintype.card_fin, mul_one, sq] using
      Budget.sum Finset.univ _ (fun i => (Budget.sum Finset.univ _ (hj i)).square)
  have h3 (I J : Fin k ↪ Fin d) : Budget (k+k) (k.factorial^2)
      ((Matrix.of fun i j => x (I i, J j)).det ^ 2) := by
    simpa only [one_pow, mul_one, sq] using
      (Budget.det (Matrix.of fun i j => x (I i, J j)) (fun i j => HX (I i,J j))).square
  have h4 := Budget.sum (picks k d) _ (fun I => Budget.sum (picks k d) _ (h3 I))
  have hc : (picks k d).card = d.descFactorial k := by
    rw [picks_univ, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  rw [hc] at h4
  exact ((h1.add h2).mono (Nat.le_add_right _ (k*2)) le_rfl).add
    (h4.mono (by unfold k; omega) le_rfl)

#print axioms uniform_energy
#print axioms residual_budget
end RA17

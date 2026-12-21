module
public import SP03.DiagPhaseLines
public import SP03.Ramification
public import SP03.DiagSectorBudget

/-! Lower bounds from one specified representative of each local branch orbit. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase
set_option maxHeartbeats 1200000
open Matrix Function DiagonalLoss Triple.Census Triple.FourSplit
abbrev ray (d : Idx 4 → ℂ) (V : ComplexMat 4) := BoundaryRoute.input d (mono 1 V)
variable {d : Idx 4 → ℂ} {V : ComplexMat 4}

theorem twist_ray : turn.mapMatrix (ray d V) = ray d V := by
  ext i j : 1
  change turn (HahnSeries.single 0 (diagonal d i j) + HahnSeries.single 1 (V i j)) = _
  rw [map_add]
  have b (x : ℂ) (p : ℚ) (w : p=0 ∨ p=1) :
      turn (HahnSeries.single p x) = HahnSeries.single p x := by
    ext q
    rw [turn_coeff,HahnSeries.coeff_single]
    split
    · subst q
      rw [(phase_one_iff _).mpr (by rcases w with rfl|rfl; exact ⟨0,by simp⟩; exact ⟨1,by simp⟩),one_mul]
    rw [mul_zero]
  rw [b _ _ (.inl rfl), b _ _ (.inr rfl)]
  rfl

def rot (A : Mat 4 F) := turn.mapMatrix A

theorem iter (A : Mat 4 F) (n : ℕ) (q : ℚ) :
    part q (rot^[n] A) = phase ((n:ℚ)*q) • part q A := by
  ext i j
  change ((rot^[n] A) i j).coeff q = phase ((n:ℚ)*q) * (A i j).coeff q
  induction n with
  | zero => simp [phase]
  | succ n ih =>
    rw [iterate_succ_apply']
    change (turn _).coeff q = _
    rw [turn_coeff,ih]
    simp only [phase,Nat.cast_succ,add_mul,one_mul,Rat.cast_add,Complex.exp_add]
    ring

theorem rotate {A : Mat 4 F} (c : critical (ray d V) A) (n : ℕ) :
    critical (ray d V) (rot^[n] A) := by
  induction n with
  | zero => exact c
  | succ n ih =>
    rw [iterate_succ_apply']
    have h := (transport turn _ _).mp ih
    rw [twist_ray] at h
    exact h


def spaced (n : ℕ) (q : ℚ) :=
  Injective (fun i : Fin n => phase ((i.val:ℚ)*q))

theorem integer_diff {x y : ℚ} (h : phase x = phase y) :
    ∃ k : ℤ, x-y = (k:ℚ) := by
  apply (phase_one_iff _).mp
  have sub : phase (x-y) = phase x / phase y := by simp [phase,sub_mul,Complex.exp_sub]
  rw [sub,h]
  exact div_self (Complex.exp_ne_zero _)

theorem reciprocal {w n : ℕ} (a : w ≤ n) : spaced w (-1/n) := by
  intro i j h
  obtain ⟨k,e⟩ := integer_diff h
  have p : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (Nat.zero_lt_of_lt i.isLt) a)
  have o : (i.val:ℤ) - j.val = -(n:ℤ)*k := by
    have t : (i.val:ℚ) - j.val = -(n:ℚ)*(k:ℚ) := by
      field_simp at e
      linarith
    exact_mod_cast t
  rcases lt_trichotomy k 0 with b|b|b
  · have c := mul_le_mul_of_nonpos_left (show k ≤ -1 from by omega) (show -(n:ℤ) ≤ 0 by omega)
    omega
  · rw [b,mul_zero] at o
    omega
  have c := mul_le_mul_of_nonpos_left (show 1 ≤ k from by omega) (show -(n:ℤ) ≤ 0 by omega)
  omega

theorem quarters : spaced 4 (-3/4) := by
  intro i j h
  obtain ⟨k,e⟩ := integer_diff h
  have o : 3*((i.val:ℤ) - j.val) = -4*k := by
    have t : 3*((i.val:ℚ) - j.val) = -4*(k:ℚ) := by linarith
    exact_mod_cast t
  omega

theorem spin_injection {ι : Type}
    (w : ι → ℕ) (q : ι → ℚ)
    (neg : ∀ i, q i < 0) (a : ∀ i, spaced (w i) (q i))
    (X : ι → Mat 4 F) (c : ∀ i, critical (ray d V) (X i))
    (l : ∀ i, low (q i) (X i)) (z : ∀ i, part (q i) (X i) ≠ 0)
    (s : ∀ i j, q i=q j → AlgBridge.line (part (q i) (X i)) =
      AlgBridge.line (part (q j) (X j)) → i=j) :
    ∃ y : (Σ i, Fin (w i)) → Esc (ray d V), Injective y ∧
      ∀ i j, (y ⟨i,j⟩).val.val = rot^[j.val] (X i) := by
  let p (i : ι) (j : Fin (w i)) := phase ((j.val:ℚ)*q i)
  have nz (i : ι) (j : Fin (w i)) : p i j ≠ 0 := Complex.exp_ne_zero _
  let Y (ij : Σ i, Fin (w i)) := rot^[ij.2.val] (X ij.1)
  have b (i : ι) (j : Fin (w i)) :
      part (q i) (Y ⟨i,j⟩) = p i j • part (q i) (X i) := iter _ _ _
  have line (i : ι) (j : Fin (w i)) :
      AlgBridge.line (part (q i) (Y ⟨i,j⟩)) = AlgBridge.line (part (q i) (X i)) := by
    rw [b]
    exact Eq.symm (Submodule.span_singleton_eq_span_singleton.mpr ⟨Units.mk0 _ (nz i j),rfl⟩)
  have e (ij : Σ i, Fin (w i)) : ¬low 0 (Y ij) := by
    obtain ⟨i,j⟩ := ij
    intro g
    have u := low_iff.mp g _ (neg i)
    rw [b] at u
    exact smul_ne_zero (nz i j) (z i) u
  let y (ij : Σ i, Fin (w i)) : Esc (ray d V) := ⟨⟨Y ij,rotate (c ij.1) _⟩,e ij⟩
  have le (i u : ι) (j : Fin (w i)) (k : Fin (w u)) (t : Y ⟨i,j⟩ = Y ⟨u,k⟩) :
      q u ≤ q i := by
    by_contra! m
    have o := congrArg (part (q i)) t
    rw [b,show part (q i) (Y ⟨u,k⟩) = phase ((k.val:ℚ)*q i) • part (q i) (X u)
      from iter _ _ _,low_iff.mp (l u) _ m,smul_zero] at o
    exact smul_ne_zero (nz i j) (z i) o
  have u : Injective y := by
    rintro ⟨i,j⟩ ⟨r,k⟩ g
    have v : Y ⟨i,j⟩ = Y ⟨r,k⟩ := congrArg (fun x => x.val.val) g
    have eq := le_antisymm (le r i k j v.symm) (le i r j k v)
    have ir := s i r eq (by rw [← line i j,← line r k,v,eq])
    subst r
    have t := congrArg (part (q i)) v
    rw [b,b] at t
    have jk : j=k := a i ((smul_left_injective ℂ (z i)) t)
    rw [jk]
  exact ⟨y,u,fun _ _ => rfl⟩

theorem many {ι : Type} [Fintype ι]
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat V))) (w : ι → ℕ) (q : ι → ℚ)
    (neg : ∀ i, q i < 0) (a : ∀ i, spaced (w i) (q i))
    (X : ι → Mat 4 F) (c : ∀ i, critical (ray d V) (X i))
    (l : ∀ i, low (q i) (X i)) (z : ∀ i, part (q i) (X i) ≠ 0)
    (s : ∀ i j, q i=q j → AlgBridge.line (part (q i) (X i)) =
      AlgBridge.line (part (q j) (X j)) → i=j) :
    (∑ i, w i) ≤ Nat.card (Esc (ray d V)) := by
  obtain ⟨_,u,_⟩ := spin_injection w q neg a X c l z s
  obtain ⟨g⟩ := complex_model
  have r := independent_input g (mono_low 1 V) (by rw [part_mono]; exact h)
  obtain ⟨t⟩ := independent_equiv r
  let := Finite.of_equiv _ t.symm
  have o := Nat.card_le_card_of_injective _ u
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma] at o
  simpa using o

end SP03.Series.DiagPhase
end

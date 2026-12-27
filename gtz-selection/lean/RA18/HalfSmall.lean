module
public import RA18.HalfDefs
@[expose] public section

/-! The case of fewer missing main pairs than original columns.
A kernel dimension count enforces every selected auxiliary equation and
one additional scalar equation for each doubly selected main pair. -/
open Matrix Finset
noncomputable section
namespace RA18.Half

variable {M N k : ℕ}

private def constraints (S : Finset (Fin M × Bool)) (T : Finset (Aux N))
    (g : Fin M → Fin N) (W : Frame (Fin N) k) (a d : ℝ) :
    ((Fin N → ℝ) × (Fin N → ℝ) × (Fin k → ℝ)) →ₗ[ℝ]
      ((↥(both S) → ℝ) × (↥T → ℝ)) where
  toFun u := (fun i => u.1 (g i), fun p => aux W a d u.1 u.2.1 u.2.2 p)
  map_add' := by
    rintro ⟨y,z,w⟩ ⟨y',z',w'⟩
    refine Prod.ext (funext fun i => rfl) (funext fun p => ?_)
    rcases p with ⟨⟨j|j,b⟩,hp⟩ <;>
      simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,aux,Sum.elim_inl,Sum.elim_inr,
        mulVec_add] <;> ring
  map_smul' := by
    rintro c ⟨y,z,w⟩
    refine Prod.ext (funext fun i => rfl) (funext fun p => ?_)
    rcases p with ⟨⟨j|j,b⟩,hp⟩ <;>
      simp only [RingHom.id_apply,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,
        aux,Sum.elim_inl,Sum.elim_inr,mulVec_smul,smul_eq_mul] <;> ring

private lemma positive_size (y z : Fin N → ℝ) (w : Fin k → ℝ)
    (hn : (y,z,w) ≠ 0) : 0 < y ⬝ᵥ y + z ⬝ᵥ z + w ⬝ᵥ w := by
  by_contra! he
  have hy := dotProduct_self_eq_zero.mp
    (le_antisymm (show y ⬝ᵥ y ≤ 0 by linarith [self_nn z,self_nn w]) (self_nn y))
  have hz := dotProduct_self_eq_zero.mp
    (le_antisymm (show z ⬝ᵥ z ≤ 0 by linarith [self_nn y,self_nn w]) (self_nn z))
  have hw := dotProduct_self_eq_zero.mp
    (le_antisymm (show w ⬝ᵥ w ≤ 0 by linarith [self_nn y,self_nn z]) (self_nn w))
  exact hn (by rw [hy,hz,hw]; rfl)

/-- A group with no double main selection and no selected first auxiliary
row yields a coordinate witness. In the remaining case every nonzero
coordinate of y is tied to z by one of the selected equations. -/
theorem small {a d : ℝ} (S : Finset (Fin M × Bool)) (T : Finset (Aux N))
    (hs : (both S).card + T.card < 2*N+k)
    (W : Frame (Fin N) k) (g : Fin M → Fin N) (ha : 0 < a) :
    ∃ (y z : Fin N → ℝ) (w : Fin k → ℝ),
      (∀ i ∈ both S, y (g i) = 0) ∧ (∀ p ∈ T, aux W a d y z w p = 0) ∧
      0 < y ⬝ᵥ y + z ⬝ᵥ z + w ⬝ᵥ w ∧
      ((∃ j, ∀ l, l ≠ j → y l = 0) ∨ a^2 * (y ⬝ᵥ y) ≤ d^2 * (z ⬝ᵥ z)) := by
  by_cases h : ∃ j : Fin N, (∀ i ∈ both S, g i ≠ j) ∧ (∀ b, (Sum.inl j,b) ∉ T)
  · obtain ⟨j,hg,ht⟩ := h
    let y : Fin N → ℝ := Pi.single j (1 : ℝ)
    have hy (l : Fin N) (hl : l ≠ j) : y l = 0 := by simp [y,hl]
    refine ⟨y,0,0,fun i hi => hy _ (hg i hi),?_,?_,Or.inl ⟨j,hy⟩⟩
    · rintro ⟨l|l,b⟩ hp
      · have hl : l ≠ j := fun e => ht b (e ▸ hp)
        simp [aux,hy l hl]
      simp [aux]
    have hn : y ≠ 0 := by
      intro he
      have := congrFun he j
      simp [y] at this
    simpa using self_pos hn
  push Not at h
  obtain ⟨⟨y,z,w⟩,hk,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := constraints S T g W a d) (by
      simp only [Module.finrank_prod,Module.finrank_pi,Fintype.card_fin,Fintype.card_coe]
      omega))
  rw [LinearMap.mem_ker] at hk
  have hg (i) (hi : i ∈ both S) : y (g i) = 0 :=
    congrFun (congrArg Prod.fst hk) ⟨i,hi⟩
  have ht (p) (hp : p ∈ T) : aux W a d y z w p = 0 :=
    congrFun (congrArg Prod.snd hk) ⟨p,hp⟩
  refine ⟨y,z,w,hg,ht,positive_size _ _ _ hn,Or.inr ?_⟩
  rw [dotProduct,dotProduct,mul_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : ∀ i ∈ both S, g i ≠ j
  · obtain ⟨b,hb⟩ := h j hj
    have he : a * y j + sgn b * d * z j = 0 := ht _ hb
    have hw := congrArg (fun t : ℝ => t^2) (eq_neg_of_add_eq_zero_left he)
    rw [← sq,← sq]
    exact le_of_eq (by cases b <;> simpa [sgn,mul_pow] using hw)
  push Not at hj
  obtain ⟨i,hi,rfl⟩ := hj
  exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ha.le _)
    (by simp [hg i hi])).trans (mul_nonneg (sq_nonneg _) (mul_self_nonneg _))

#print axioms small
end RA18.Half

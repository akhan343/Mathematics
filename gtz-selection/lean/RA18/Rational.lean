module
public import RA18.Spectral
@[expose] public section
/-! Completeness as well as soundness of the rational obstruction test. -/
open Matrix
noncomputable section
namespace RA18

variable {n r : ℕ}

def liftQ (A : Matrix (Fin n) (Fin r) ℚ) : Frame (Fin n) r :=
  A.map (Rat.castHom ℝ)

def gap {R : Type} [CommRing R] (A : Matrix (Fin n) (Fin r) R)
    (e : Fin r ↪ Fin n) (x : Fin r → R) : R :=
  (n:R) * ((rows A e *ᵥ x) ⬝ᵥ (rows A e *ᵥ x)) - (A *ᵥ x) ⬝ᵥ (A *ᵥ x)

def Certificate (A : Matrix (Fin n) (Fin r) ℚ) : Prop :=
  (Aᵀ * A).det ≠ 0 ∧ ∀ e : Fin r ↪ Fin n, ∃ x : Fin r → ℚ, gap A e x < 0

lemma lift_full (A : Matrix (Fin n) (Fin r) ℚ) :
    full (liftQ A) ↔ (Aᵀ * A).det ≠ 0 := by
  rw [full_iff]
  have h : ((Aᵀ * A).det : ℝ) = ((liftQ A)ᵀ * liftQ A).det := by
    rw [← Rat.coe_castHom, RingHom.map_det]
    change ((Aᵀ * A).map (Rat.castHom ℝ)).det = _
    rw [Matrix.map_mul]; rfl
  rw [← h]
  simp

lemma lift_gap (A : Matrix (Fin n) (Fin r) ℚ) (e : Fin r ↪ Fin n) (x : Fin r → ℚ) :
    gap (liftQ A) e (fun i => (x i:ℝ)) = ((gap (R := ℚ) A e x):ℝ) := by
  simp [gap,rows,liftQ,mulVec,dotProduct]

lemma matrix_dense : DenseRange (liftQ (n := n) (r := r)) := by
  exact DenseRange.piMap (ι := Fin n) (X := fun _ => Fin r → ℚ) (Y := fun _ => Fin r → ℝ)
    (f := fun _ => fun v i => (v i:ℝ)) (fun _ =>
      DenseRange.piMap (f := fun _ => (Rat.cast : ℚ → ℝ)) fun _ => Rat.denseRange_cast)

lemma denseVec : DenseRange (fun v : Fin r → ℚ => fun i => (v i:ℝ)) :=
  DenseRange.piMap (f := fun _ => (Rat.cast : ℚ → ℝ)) fun _ => Rat.denseRange_cast

theorem rational_test (A : Matrix (Fin n) (Fin r) ℚ) (e : Fin r ↪ Fin n) :
    (slack (liftQ A) e).PosSemidef ↔ ∀ x : Fin r → ℚ, 0 ≤ gap A e x := by
  rw [psd_iff]
  have he : dominates (liftQ A) e ↔ ∀ x : Fin r → ℝ, 0 ≤ gap (liftQ A) e x := by
    simp [dominates,gap]
  rw [he]
  constructor
  · intro h x
    have hh := h (fun i => (x i:ℝ))
    rw [lift_gap] at hh
    exact_mod_cast hh
  · intro h x
    by_contra! hx
    have ho : IsOpen {v : Fin r → ℝ | gap (liftQ A) e v < 0} :=
      isOpen_lt (by unfold gap; fun_prop) continuous_const
    obtain ⟨v,hv⟩ := denseVec.exists_mem_open ho ⟨x,hx⟩
    change gap (liftQ A) e (fun i => (v i:ℝ)) < 0 at hv
    rw [lift_gap] at hv
    exact (h v).not_gt (by exact_mod_cast hv)

lemma bad_open : IsOpen {A : Frame (Fin n) r | full A ∧ ∀ e, ∃ x, gap A e x < 0} := by
  classical
  have h : IsOpen {A : Frame (Fin n) r | full A} := by
    simp only [full_iff]
    exact isOpen_ne_fun (continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_det
      continuous_const
  change IsOpen ({A : Frame (Fin n) r | full A} ∩ {A | ∀ e, ∃ x, gap A e x < 0})
  refine h.inter ?_
  simp only [Set.ofPred_forall,Set.ofPred_exists]
  refine isOpen_iInter_of_finite fun e => isOpen_iUnion fun x => isOpen_lt ?_ continuous_const
  unfold gap rows
  fun_prop

/-- Every open neighborhood of every strictly failing frame contains a
full-rank rational frame with an all-selections rational certificate. -/
theorem approximate {A : Frame (Fin n) r} (ha : full A) (h : ∀ e, ¬ dominates A e)
    {s : Set (Frame (Fin n) r)} (hs : IsOpen s) (hm : A ∈ s) :
    ∃ B : Matrix (Fin n) (Fin r) ℚ, liftQ B ∈ s ∧ Certificate B := by
  have he : ∀ e, ∃ x, gap A e x < 0 := by
    intro e
    specialize h e
    unfold dominates at h
    push Not at h
    simpa [gap,sub_neg] using h
  obtain ⟨B,hB,hF,hg⟩ := matrix_dense.exists_mem_open (hs.inter bad_open) ⟨A,hm,ha,he⟩
  refine ⟨B,hB,(lift_full B).mp hF,fun e => ?_⟩
  by_contra! hn
  obtain ⟨x,hx⟩ := hg e
  have hf := (psd_iff _ _).mp ((rational_test B e).mpr hn) x
  simp only [Fintype.card_fin] at hf
  exact (not_lt.mpr hf) (sub_neg.mp hx)

theorem certificate_sound {A : Matrix (Fin n) (Fin r) ℚ} (ha : Certificate A) :
    ¬ statement n r := by
  intro h
  have hf := (lift_full A).mpr ha.1
  obtain ⟨e,he⟩ := h (normalizeFrame (liftQ A)) (normalized hf)
  have he' : floorAt (Fintype.card (Fin n)) (rows (normalizeFrame (liftQ A)) e) := by simpa
  obtain ⟨x,hx⟩ := ha.2 e
  exact hx.not_ge ((rational_test A e).mp ((normalize_iff hf e).mp he') x)

theorem rational_iff (n r : ℕ) :
    ¬ statement n r ↔ ∃ A : Matrix (Fin n) (Fin r) ℚ, Certificate A := by
  refine ⟨fun h => ?_,fun ⟨_,ha⟩ => certificate_sound ha⟩
  unfold statement at h
  push Not at h
  obtain ⟨U,ho,h⟩ := h
  have hh : ∀ e, ¬ dominates U e := by
    intro e hd
    exact h e (fun x => by simpa only [norm_eq ho,Fintype.card_fin] using hd x)
  obtain ⟨B,_,hb⟩ := approximate (ortho_full ho) hh isOpen_univ (Set.mem_univ U)
  exact ⟨B,hb⟩

theorem universal_iff :
    Conjecture ↔ ∀ n r : ℕ, 1 ≤ r → r < n →
      ∀ A : Matrix (Fin n) (Fin r) ℚ, ¬ Certificate A := by
  simp only [Conjecture,← not_exists,← rational_iff,not_not]

end RA18

module
public import RA18.Attainment
@[expose] public section
/-! A tie-break on the whole compact problem. The frame is allowed to
vary while the sum of squares of the masses is maximized. -/
open Matrix Finset Filter Topology
open scoped Classical
noncomputable section
namespace RA18.Contact
variable {n r : ℕ} {A : Frame (Fin n) r} {w : Fin n → ℝ}

structure Extremal (A : Frame (Fin n) r) (w : Fin n → ℝ) : Prop where
  rank : full A
  ok : Feasible A w
  pos : ∀ i, 0 < w i
  small : mass w < 1
  best : ∀ B : Frame (Fin n) r, full B → ∀ v, Feasible B v →
    mass w ≤ mass v ∧ (mass v = mass w → magnitude v ≤ magnitude w)
  persist : ∀ B : Frame (Fin n) r, full B → Feasible B w →
    (∀ U, Covers B w U → Covers A w U) → ∀ U, Covers A w U → Covers B w U

lemma Extremal.lt (h : Extremal A w) (i) : w i < 1 :=
  (single_le_sum (s := univ) (f := w) (fun j _ => h.ok.1 j)
    (mem_univ i)).trans_lt h.small

lemma normalizedFeasible (ha : full A) (hf : Feasible A w) :
    Feasible (normalizeFrame A) w := by
  refine ⟨hf.1,hf.2.1,fun S => ?_⟩
  obtain ⟨x,hx,hv⟩ := hf.2.2 S
  let y := root A *ᵥ x
  have he : normalizeFrame A *ᵥ y = A *ᵥ x := by
    unfold normalizeFrame y
    rw [mulVec_mulVec,Matrix.mul_assoc,nonsing_inv_mul _ (root_unit ha),Matrix.mul_one]
  refine ⟨y,?_,?_⟩
  · intro hy
    apply hx
    apply ha
    rw [← he,hy,mulVec_zero,mulVec_zero]
  simpa only [sample,cost,he] using hv

lemma critical_positive {R : ℕ} (hmin : below R n) (hr : 0 < r)
    (hb : r ≤ R) (hn : r < n) (ha : full A)
    (hf : Feasible A w) (hs : mass w < 1) : ∀ i, 0 < w i := by
  have hc := Fintype.card_fin n
  have hp : 0 < Fintype.card (Fin n) := by omega
  obtain ⟨h1,h2,h3⟩ := inflation hp hf hs
  have hW : ¬ Weighted A (inflate w) := by
    rintro ⟨t,ht,he⟩
    apply forbidden hf (by omega) univ t ht (inflate w) _ he
    intro x hx
    obtain ⟨i,hi⟩ : ∃ i, (A *ᵥ x) i ≠ 0 := by
      by_contra! hn'
      exact hx (ha (by rw [mulVec_zero]; exact funext hn'))
    exact sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_right (h1 a).le (sq_nonneg _))
      ⟨i,mem_univ _,mul_lt_mul_of_pos_right (h1 i) (sq_pos_of_ne_zero hi)⟩
  have hw : window R n r := Or.inl hb
  obtain ⟨u,hu,hlt,ht,hu'⟩ := interior_bad A hmin hc hw _ h2 h3.le hW
  have hg := minimal_rigid A hmin hc hw u (fun i => (hu i).le) ht.le hu'
  exact positive hmin hc hb hn hu hlt ht
    ⟨ha,spherical_of_rigid hg,rigid_independent hg,hu'⟩ hf hs

theorem extremal_of_failure {R : ℕ} (hmin : below R n) (hr : 0 < r)
    (hb : r ≤ R) (hn : r < n) (ha : full A)
    (hf : Feasible A w) (hs : mass w < 1) :
    ∃ (B : Frame (Fin n) r) (u : Fin n → ℝ), Extremal B u := by
  let P : Data n r := (normalizeFrame A,w)
  have hp : P ∈ space n r := ⟨normalized ha,normalizedFeasible ha hf⟩
  obtain ⟨Q,hq,hq'⟩ := (compact_space n r).exists_isMinOn ⟨P,hp⟩
    (show ContinuousOn (fun p : Data n r => mass p.2) _ by unfold mass; fun_prop)
  have hc := (compact_space n r).inter_right (isClosed_eq
    (show Continuous (fun p : Data n r => mass p.2) by unfold mass; fun_prop)
    (continuous_const (y := mass Q.2)))
  obtain ⟨⟨B,u⟩,⟨⟨ho,hb'⟩,he⟩,hmax⟩ := hc.exists_isMaxOn ⟨Q,hq,rfl⟩
    (show ContinuousOn (fun p : Data n r => magnitude p.2) _ by unfold magnitude; fun_prop)
  change mass u = mass Q.2 at he
  have hl : mass u < 1 := he.trans_lt ((hq' hp).trans_lt hs)
  have hu := critical_positive hmin hr hb hn (ortho_full ho) hb' hl
  let H : ℕ → Prop := fun m => ∃ C : Frame (Fin n) r,
    full C ∧ Feasible C u ∧ Fintype.card (Hit C u) = m
  have hx : ∃ m, H m := ⟨_,_,ortho_full ho,hb',rfl⟩
  obtain ⟨C,hC,hCu,hcount⟩ := Nat.find_spec hx
  refine ⟨C,u,hC,hCu,hu,hl,?_,?_⟩
  · intro D hd v hv
    have hm : (normalizeFrame D,v) ∈ space n r :=
      ⟨normalized hd,normalizedFeasible hd hv⟩
    exact ⟨he.trans_le (hq' hm),fun h => hmax ⟨hm,h.trans he⟩⟩
  intro D hd hv hsub S hS
  let f : Hit D u → Hit C u := fun T => ⟨T.val,hsub _ T.property⟩
  have hi : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun T : Hit C u => T.val) h)
  have hle : Fintype.card (Hit C u) ≤ Fintype.card (Hit D u) :=
    hcount.trans_le (Nat.find_min' hx ⟨D,hd,hv,rfl⟩)
  have hsurj := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hi,le_antisymm (Fintype.card_le_of_injective f hi) hle⟩
  obtain ⟨T,ht⟩ := hsurj.2 ⟨S,hS⟩
  have hte : T.val = S := congrArg Subtype.val ht
  exact hte ▸ T.property

theorem extremal_band {R : ℕ} (hn : ¬ Band R) :
    ∃ n r, 3 ≤ r ∧ r ≤ R ∧ 2*r ≤ n ∧ n ≤ (r+1).choose 2 ∧
    ∃ (A : Frame (Fin n) r) (w : Fin n → ℝ), Extremal A w := by
  have he : ∃ l, badSize R l := by
    rw [paired_iff] at hn
    push Not at hn
    obtain ⟨l,_,r,k,ι,inst,hc,hd,_,hb,_,B,N,u,hp,_,ht,_,_,ha,_⟩ := hn
    exact ⟨l,r,ι,inst,hc,by unfold window; omega,B,u,fun i => (hp i).le,ht.le,ha.2.2.2⟩
  let l := Nat.find he
  have hm : below R l := fun _ => Nat.find_min he
  have build {s : ℕ} {ι : Type} [Fintype ι] (hc : Fintype.card ι = l) (hr : 3 ≤ s)
      (hb : s ≤ R) (hd : 2*s ≤ l) (hl : l ≤ (s+1).choose 2)
      (B : Frame ι s) (u : ι → ℝ) (hp : ∀ i, 0 < u i) (ht : ∑ i, u i = 1)
      (ha : Critical B u) :
      ∃ n r, 3 ≤ r ∧ r ≤ R ∧ 2*r ≤ n ∧ n ≤ (r+1).choose 2 ∧
      ∃ (A : Frame (Fin n) r) (w : Fin n → ℝ), Extremal A w := by
    let E := (Fintype.equivFin ι).symm
    let C := B.submatrix E id
    have hC : full C := by
      intro x y h
      apply ha.1
      ext i
      obtain ⟨j,rfl⟩ := E.surjective i
      exact congrFun h j
    have hW : ¬Weighted C (u ∘ E) := by
      rintro ⟨T,hT,he'⟩
      apply ha.2.2.2
      refine ⟨T.map E.toEmbedding,by simpa,fun x => ?_⟩
      rw [← E.sum_comp (fun i => u i * ((B *ᵥ x) i)^2),sum_map]
      exact he' x
    obtain ⟨w,hf,hs⟩ := shrink C (u ∘ E) (fun i => hp _) ((E.sum_comp u).trans ht) hW
    refine ⟨_,s,hr,hb,hd.trans_eq hc.symm,hc.trans_le hl,?_⟩
    exact extremal_of_failure (hc.symm ▸ hm) (by omega) hb (by omega) hC hf hs
  obtain ⟨s,k,ι,inst,hc,hd,hr,hb,hl,B,N,u,hp,hu,ht,_,_,ha,hn'⟩ :=
    minimal_paired hm (Nat.find_spec he)
  rcases le_total s k with e|e
  · rw [min_eq_left e] at hl
    exact build hc (by omega) (by omega) (by omega) hl B u hp ht ha
  rw [min_eq_right e] at hl
  exact build hc (by omega) (by omega) (by omega) hl _ u hp ht hn'
end RA18.Contact

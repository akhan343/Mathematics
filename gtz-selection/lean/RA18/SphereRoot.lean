module
public import RA18.NearTetra
public import RA18.Recompress
@[expose] public section

/-!
Reduction of the spherical selection question to six weighted labels.
Padding uses zero weights and no rank-two selection result.
-/
open Matrix Finset RA18.NearTetra
noncomputable section
namespace RA18.Sphere
set_option maxHeartbeats 1500000
set_option linter.style.longLine false

abbrev Idx := Fin 3
abbrev Six := Idx ⊕ Idx
abbrev Mat := Frame Idx 3
abbrev Rows := Frame Six 3
abbrev Weights := Six → ℝ

def Statement := ∀ {ι : Type} [Fintype ι] (A : Frame ι 3) (w : ι → ℝ),
    (∀ i, A i ⬝ᵥ A i=1) → (∀ i, 0 ≤ w i) → Volume.isotropic A w →
      ∃ e : Fin 3 ↪ ι, floorAt 3 (rows A e)

def WeakStatement := ∀ {ι : Type} [Fintype ι] (A : Frame ι 3) (w : ι → ℝ),
    (∀ i, A i ⬝ᵥ A i=1) → (∀ i, 0 ≤ w i) → Volume.isotropic A w →
      WeakMiss A → Tight A

structure Bad (A : Rows) (w : Weights) : Prop where
  unit : UnitFamily A
  iso : Isotropy A w
  miss : WeakMiss A
  fails : ¬Tight A

variable {ι : Type} [Fintype ι] {A : Frame ι 3} {w : ι → ℝ}

lemma total (hu : UnitFamily A) (hi : Volume.isotropic A w) : ∑ i, w i=3 := by
  unfold Volume.isotropic at hi
  unfold UnitFamily unitVec at hu
  simpa [Matrix.trace_sum,Matrix.trace_smul,Matrix.trace_vecMulVec,hu] using
    congrArg Matrix.trace hi

omit [Fintype ι] in
lemma restrict_winner {κ : Type} {B : Frame κ 3} (hm : ∀ i, Members A (B i))
    (hw : Winner B) : Winner A := by
  obtain ⟨e,he⟩ := hw
  apply winner_of_members (hm (e 0)) (hm (e 1)) (hm (e 2))
  have ht : rows B e = tri (B (e 0)) (B (e 1)) (B (e 2)) := by
    ext i j
    fin_cases i <;> rfl
  rwa [← ht]

omit [Fintype ι] in
lemma inherit_member {κ : Type} {B : Frame κ 3} (hm : ∀ i, Members A (B i))
    {v : Vec} (hv : Members B v) : Members A v := by
  obtain ⟨i,rfl|rfl⟩ := hv
  · exact hm i
  · exact (hm i).neg

omit [Fintype ι] in
lemma inherit_miss {κ : Type} {B : Frame κ 3} (hm : ∀ i, Members A (B i))
    (he : WeakMiss A) : WeakMiss B :=
  fun a b c ha hb hc hx => he a b c (inherit_member hm ha)
    (inherit_member hm hb) (inherit_member hm hc) hx

omit [Fintype ι] in
lemma inherit_tight {κ : Type} {B : Frame κ 3} (hm : ∀ i, Members A (B i))
    (ht : Tight B) : Tight A := by
  obtain ⟨a,b,c,ha,hb,hc,hx⟩ := ht
  exact ⟨a,b,c,inherit_member hm ha,inherit_member hm hb,inherit_member hm hc,hx⟩

lemma padding (hu : UnitFamily A) (hi : Isotropy A w)
    (hc : Fintype.card ι ≤ 6) (hmiss : WeakMiss A) (hf : ¬Tight A) :
    ∃ (B : Rows) (m : Weights), Bad B m := by
  classical
  obtain ⟨i⟩ : Nonempty ι := by
    by_contra! he
    have := hi.total
    simp at this
  let κ := ι ⊕ Fin (6-Fintype.card ι)
  let f : κ → ι := Sum.elim id (fun _ => i)
  let d : κ → ℝ := Sum.elim w (fun _ => 0)
  have card : Fintype.card Six = Fintype.card κ := by
    simp [Six,Idx,κ]
    omega
  let e : Six ≃ κ := Fintype.equivOfCardEq card
  let B : Rows := Matrix.of fun j => A (f (e j))
  have hB : UnitFamily B := fun j => hu (f (e j))
  have hb : ∀ j, Members A (B j) := fun j => member A _
  have hd : ∀ j, 0 ≤ d j := by
    intro j
    cases j
    · exact hi.nn _
    · exact le_rfl
  have cov : Volume.isotropic B (d ∘ e) := by
    unfold Volume.isotropic
    change ∑ j, d (e j) • vecMulVec (A (f (e j))) (A (f (e j))) = _
    rw [e.sum_comp (fun j => d j • vecMulVec (A (f j)) (A (f j)))]
    change (∑ j : ι ⊕ Fin (6-Fintype.card ι), d j • vecMulVec (A (f j)) (A (f j))) = _
    simpa [Fintype.sum_sum_type,d,f,Volume.isotropic] using hi.cov
  exact ⟨B,d ∘ e,hB,⟨fun j => hd _,total hB cov,cov⟩,inherit_miss hb hmiss,fun hw => hf (inherit_tight hb hw)⟩

lemma compress (hu : UnitFamily A) (hw : ∀ i, 0 ≤ w i)
    (hi : Volume.isotropic A w) (hmiss : WeakMiss A) (hf : ¬Tight A) : ∃ B m, Bad B m := by
  classical
  obtain ⟨s,u,hc,hn,_,he⟩ := Volume.Recompress.sparse A w hw hi
  let C := A.submatrix (Subtype.val : s → ι) id
  let d : s → ℝ := fun i => u i.val
  have hC : UnitFamily C := fun j => hu j.val
  have his : Volume.isotropic C d := by
    rw [← sum_coe_sort] at he
    exact he
  have hcard : Fintype.card s ≤ 6 := by
    norm_num [Volume.Recompress.cap,Nat.choose] at hc
    rw [Fintype.card_coe]
    exact_mod_cast hc
  have hm : ∀ j, Members A (C j) := fun j : s => member A j.val
  have hbad : ¬Tight C := fun h => hf (inherit_tight hm h)
  exact padding hC ⟨fun i => hn i.val i.property,total hC his,his⟩ hcard (inherit_miss hm hmiss) hbad

variable {B : Rows} {m : Weights} {a b c : Vec}

lemma gram_triple (A : Rows) (s : Finset Six) (hs : s.card=3) :
    ∃ i j k, (Volume.rowGram A s).det=Vol (A i) (A j) (A k) := by
  let e := (Fintype.equivFinOfCardEq (show Fintype.card s=3 by simpa using hs)).symm
  let T := tri (A (e 0).val) (A (e 1).val) (A (e 2).val)
  have h : (Volume.rowGram A s).submatrix e e=T*Tᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨(e 0).val,(e 1).val,(e 2).val,?_⟩
  rw [← det_submatrix_equiv_self e,h,det_mul,det_transpose,Vol,pow_two]

lemma Bad.maximum (h : Bad B m) : ∃ i j k, Top B (B i) (B j) (B k) ∧
    12/25 ≤ Vol (B i) (B j) (B k) := by
  obtain ⟨s,hs,he⟩ := Volume.Recompress.three B m h.iso.nn h.iso.cov h.iso.total
  obtain ⟨i,j,k,hk⟩ := gram_triple B s hs
  obtain ⟨⟨u,v,w⟩,_,hf⟩ := univ.exists_max_image
    (fun t : Six × Six × Six => Vol (B t.1) (B t.2.1) (B t.2.2)) univ_nonempty
  exact ⟨u,v,w,fun l p q => hf (l,p,q) (mem_univ _),
    (he.trans_eq hk).trans (hf (i,j,k) (mem_univ _))⟩

lemma Bad.pivot (h : Bad B m) (ht : Top B a b c) (i : Six) :
    3 ≤ Vol a b c * (3-m i)^2 := by
  have hn : B i ≠ 0 := by
    intro he
    have hh : B i ⬝ᵥ B i=1 := h.unit i
    simp [he] at hh
  obtain ⟨s,hs,_,hp⟩ := Volume.Recompress.anchored B m h.iso.nn h.iso.cov i hn
  obtain ⟨l,j,k,he⟩ := gram_triple B s hs
  rw [show B i ⬝ᵥ B i=1 from h.unit i,h.iso.total,he,Volume.Recompress.formula] at hp
  norm_num [Nat.factorial] at hp
  linarith only [hp,mul_le_mul_of_nonneg_right (ht l j k) (sq_nonneg (3-m i))]

#print axioms compress
#print axioms Bad.pivot
end RA18.Sphere

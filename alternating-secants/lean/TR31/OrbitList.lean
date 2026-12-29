module
public import TR31.OrbitDegenerate
public import TR31.OrbitGroups

/-! # Combining coordinate transfer rules in lists with repeated groups -/
@[expose] public section
noncomputable section
namespace TR31.Orbit
open Module
variable {p n r s : ℕ} {α β : Type}

/-- Realize a prescribed subspace inside the span of translates of a family. -/
def Covers (F : α → Space p n) (U : Space p n) : Prop :=
  ∃ g, U ≤ Span F g

def Shows (L : List (Space p n)) (U : Space p n) := Covers L.get U
def Preserves (L L' : List (Space p n)) := ∀ U, Shows L U → Shows L' U

lemma Covers.sum_iff (F : α → Space p n) (G : β → Space p n) (U : Space p n) :
    Covers (Sum.elim F G) U ↔ ∃ X Y, Covers F X ∧ Covers G Y ∧ U ≤ X ⊔ Y := by
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨_,_,⟨g ∘ Sum.inl,le_rfl⟩,⟨g ∘ Sum.inr,le_rfl⟩,by rwa [Span,iSup_sum] at hg⟩
  · rintro ⟨X,Y,⟨g,hg⟩,⟨f,hf⟩,h⟩
    refine ⟨Sum.elim g f,h.trans ?_⟩
    rw [Span,iSup_sum]
    exact sup_le_sup hg hf

lemma Covers.reindex {F : α → Space p n} {G : β → Space p n} (U : Space p n)
    (e : α ≃ β) (h : ∀ i, F i = G (e i)) : Covers F U ↔ Covers G U := by
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨g ∘ e.symm,hg.trans (iSup_le ?_)⟩
    exact fun i => le_iSup_of_le (e i) (by rw [h]; simp)
  · rintro ⟨g,hg⟩
    refine ⟨g ∘ e,hg.trans (iSup_le ?_)⟩
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    exact le_iSup_of_le i (by rw [h]; exact le_rfl)

lemma Shows.append (L M : List (Space p n)) (U : Space p n) :
    Shows (L ++ M) U ↔ ∃ X Y, Shows L X ∧ Shows M Y ∧ U ≤ X ⊔ Y := by
  let e : Fin L.length ⊕ Fin M.length ≃ Fin (L++M).length :=
    finSumFinEquiv.trans (finCongr (List.length_append).symm)
  rw [Shows,← Covers.reindex (F:=Sum.elim L.get M.get) U e,Covers.sum_iff]
  · rfl
  · rintro (i|j)
    · simp [e,List.get_eq_getElem,List.getElem_append_left]
    · simp [e,List.get_eq_getElem,List.getElem_append_right]

lemma Shows.single (S U : Space p n) : Shows [S] U ↔ ∃ g, U ≤ move g S := by
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨g 0,hg.trans (iSup_le ?_)⟩
    intro i
    have he : i = 0 := by apply Fin.ext; simp
    rw [he]
    exact le_rfl
  · rintro ⟨g,hg⟩
    exact ⟨fun _ => g,le_iSup_of_le 0 hg⟩

lemma Shows.nil (U : Space p n) : Shows [] U ↔ U ≤ ⊥ := by
  constructor
  · rintro ⟨_,hg⟩
    exact hg.trans (iSup_le fun i => Fin.elim0 i)
  · exact fun h => ⟨Fin.elim0,h.trans bot_le⟩

lemma Shows.cons (S U : Space p n) (L : List (Space p n)) :
    Shows (S::L) U ↔ ∃ g X, Shows L X ∧ U ≤ move g S ⊔ X := by
  rw [show S::L=[S]++L from rfl,Shows.append]
  constructor
  · rintro ⟨A,B,hA,hB,h⟩
    obtain ⟨g,hg⟩ := (Shows.single _ _).mp hA
    exact ⟨g,B,hB,h.trans (sup_le_sup_right hg _)⟩
  · rintro ⟨g,X,hx,h⟩
    exact ⟨_,_,(Shows.single _ _).mpr ⟨g,le_rfl⟩,hx,h⟩

namespace Preserves
variable {A B C D : List (Space p n)}

@[refl] lemma refl (A : List (Space p n)) : Preserves A A := fun _ h => h

@[trans] lemma trans (h : Preserves A B) (k : Preserves B C) : Preserves A C :=
  fun _ t => k _ (h _ t)

lemma append (h : Preserves A B) (k : Preserves C D) :
    Preserves (A++C) (B++D) := by
  intro U hu
  obtain ⟨X,Y,hx,hy,he⟩ := (Shows.append _ _ _).mp hu
  exact (Shows.append _ _ _).mpr ⟨X,Y,h _ hx,k _ hy,he⟩

lemma perm (h : A.Perm B) : Preserves A B := by
  induction h with
  | nil => exact refl _
  | cons x _ ih => exact append (refl [x]) ih
  | swap x y l =>
    intro U hu
    obtain ⟨gy,Y,hy,h₁⟩ := (Shows.cons _ _ _).mp hu
    obtain ⟨gx,X,hx,h₂⟩ := (Shows.cons _ _ _).mp hy
    refine (Shows.cons _ _ _).mpr ⟨gx,move gy y ⊔ X,
      (Shows.cons _ _ _).mpr ⟨gy,X,hx,le_rfl⟩,?_⟩
    exact (h₁.trans (sup_le_sup_left h₂ _)).trans_eq (sup_left_comm _ _ _)
  | trans _ _ h k => exact h.trans k

lemma single {S U : Space p n} (h : ∃ g, S ≤ move g U) : Preserves [S] [U] := by
  obtain ⟨g,hg⟩ := h
  intro X hx
  obtain ⟨f,hf⟩ := (Shows.single _ _).mp hx
  refine (Shows.single _ _).mpr ⟨g.trans f,?_⟩
  rw [← move_trans]
  exact hf.trans (Submodule.map_mono hg)

lemma replicate {S U : Space p n} (h : ∃ g, S ≤ move g U) (k : ℕ) :
    Preserves (List.replicate k S) (List.replicate k U) := by
  induction k with
  | zero => exact refl _
  | succ k ih => exact append (single h) ih

lemma nil (B : List (Space p n)) : Preserves [] B := by
  intro X hx
  exact ⟨fun _ => LinearEquiv.refl _ _,((Shows.nil _).mp hx).trans bot_le⟩

lemma pair {S U : Space p n} (f g : Auto n) :
    Preserves [move f S ⊔ move g U] [S,U] := by
  intro X hx
  obtain ⟨a,ha⟩ := (Shows.single _ _).mp hx
  rw [move_sup,move_trans,move_trans] at ha
  exact (Shows.cons _ _ _).mpr ⟨_,_,(Shows.single _ _).mpr ⟨_,le_rfl⟩,ha⟩

lemma good (h : Preserves A B) (ha : Good A.get r) : Good B.get r := by
  obtain ⟨g,hg⟩ := ha
  obtain ⟨f,hf⟩ := h (Span A.get g) ⟨g,le_rfl⟩
  exact ⟨f,hg.trans (Submodule.finrank_mono hf)⟩
end Preserves

/-- One list of changes of basis on the common coordinate hyperplane will
work for both children, regardless of the orientation of each individual cut. -/
def Splits (P : List (Space (p+1) (n+1))) (A : List (Space (p+1) n))
    (B : List (Space p n)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (M : ι → Space (p+1) (n+1))
    (X : ι → Space (p+1) n) (Y : ι → Space p n),
    (∀ i, Approaches (direct (X i) (Y i)) (M i)) ∧
    (∀ U, Covers M U → Shows P U) ∧
    (∀ U, Shows A U → Covers X U) ∧
    (∀ U, Shows B U → Covers Y U)

namespace Splits
variable {P P' : List (Space (p+1) (n+1))}
  {A A' : List (Space (p+1) n)} {B B' : List (Space p n)}

theorem good (h : Splits P A B) (ha : Good A.get r) (hb : Good B.get s) :
    Good P.get (r+s) := by
  obtain ⟨ι,fi,M,X,Y,hm,hP,hA,hB⟩ := h
  have hh {p : ℕ} {L : List (Space p n)} {F : ι → Space p n} {u : ℕ}
      (h : ∀ U, Shows L U → Covers F U) (hg : Good L.get u) : Good F u := by
    obtain ⟨g,hg⟩ := hg
    obtain ⟨f,hf⟩ := h (Span L.get g) ⟨g,le_rfl⟩
    exact ⟨f,hg.trans (Submodule.finrank_mono hf)⟩
  obtain ⟨g,hg⟩ := mixed_cut hm (hh hA ha) (hh hB hb)
  obtain ⟨f,hf⟩ := hP (Span M g) ⟨g,le_rfl⟩
  exact ⟨f,hg.trans (Submodule.finrank_mono hf)⟩

lemma transport (h : Splits P A B) (hp : Preserves P P')
    (ha : Preserves A' A) (hb : Preserves B' B) : Splits P' A' B' := by
  obtain ⟨ι,fi,M,X,Y,hm,hP,hA,hB⟩ := h
  exact ⟨_,fi,M,X,Y,hm,fun _ hu => hp _ (hP _ hu),
    fun _ hu => hA _ (ha _ hu),fun _ hu => hB _ (hb _ hu)⟩

lemma append (h : Splits P A B) (h' : Splits P' A' B') :
    Splits (P++P') (A++A') (B++B') := by
  obtain ⟨ι,fi,M,X,Y,hm,hP,hA,hB⟩ := h
  obtain ⟨κ,fk,N,R,S,hn,hQ,hR,hS⟩ := h'
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim M N,Sum.elim X R,Sum.elim Y S,?_,?_,?_,?_⟩
  · exact Sum.rec hm hn
  · intro U hu
    obtain ⟨A,B,hA',hB',he⟩ := (Covers.sum_iff _ _ _).mp hu
    exact (Shows.append _ _ _).mpr ⟨A,B,hP _ hA',hQ _ hB',he⟩
  · intro U hu
    obtain ⟨A,B,hA',hB',he⟩ := (Shows.append _ _ _).mp hu
    exact (Covers.sum_iff _ _ _).mpr ⟨A,B,hA _ hA',hR _ hB',he⟩
  · intro U hu
    obtain ⟨A,B,hA',hB',he⟩ := (Shows.append _ _ _).mp hu
    exact (Covers.sum_iff _ _ _).mpr ⟨A,B,hB _ hA',hS _ hB',he⟩

lemma nil : Splits ([] : List (Space (p+1) (n+1))) [] [] :=
  ⟨Fin 0,inferInstance,([] : List (Space (p+1) (n+1))).get,
    ([] : List (Space (p+1) n)).get,([] : List (Space p n)).get,
    (fun i => Fin.elim0 i),fun _ h => h,fun _ h => h,fun _ h => h⟩

lemma single {U : Space (p+1) (n+1)} {X : Space (p+1) n} {Y : Space p n}
    (h : Approaches (direct X Y) U) : Splits [U] [X] [Y] :=
  ⟨Fin 1,inferInstance,[U].get,[X].get,[Y].get,
    (fun i => by fin_cases i; exact h),fun _ h => h,fun _ h => h,fun _ h => h⟩

lemma replicate (h : Splits P A B) (k : ℕ) :
    Splits ((List.replicate k P).flatten) ((List.replicate k A).flatten)
      ((List.replicate k B).flatten) := by
  induction k with
  | zero => exact nil
  | succ k ih => exact h.append ih

end Splits
end TR31.Orbit

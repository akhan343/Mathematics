module
public import MF25.Growth

/-! A conservative chronological enumeration at six products.
Lists store the newest degree first. Zero marks an unchanged span. -/
@[expose] public section
namespace MF25.History
open Polynomial

def basis (l : List ℕ) := 0 :: 1 :: l
def D (l : List ℕ) : Finset ℕ := (basis l).toFinset

def changes (l : List ℕ) (a b : ℕ) : List ℕ :=
  if a+b ∈ basis l then (List.range (a+b)).filter fun z => z ∉ basis l else [a+b]

def choices (l : List ℕ) : List ℕ :=
  (0 :: (basis l).flatMap fun a => (basis l).flatMap (changes l a)).eraseDups

def big (l : List ℕ) (n : ℕ) := (basis l).any fun d => decide (2^n ≤ 2*d)

def paths : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (paths n).flatMap fun l =>
      ((choices l).map fun z => z::l).filter fun v => big v (n+1)

def candidates := ((paths 6).filter fun l => 32 ∈ basis l).map List.reverse

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem count : candidates.length = 70 := by decide +kernel


variable {l : List ℕ} {z m : ℕ} {V : Space ℝ} {S : Finset ℝ}

theorem memD {d : ℕ} : d ∈ D l ↔ d ∈ basis l := List.mem_toFinset

theorem grow : D (z::l) = insert z (D l) := by
  ext; simp only [memD,basis,List.mem_cons,Finset.mem_insert]; tauto

theorem zero : D (0::l) = D l := by
  rw [grow,Finset.insert_eq_of_mem (memD.mpr (by simp [basis]))]

def Allowed (l : List ℕ) (z : ℕ) :=
  z = 0 ∨ ∃ a ∈ D l, ∃ b ∈ D l, z ∉ D l ∧ z ≤ a+b ∧ (z = a+b ∨ a+b ∈ D l)

theorem choice (h : Allowed l z) : z ∈ choices l := by
  rw [choices,List.mem_eraseDups,List.mem_cons]
  rcases h with hz|⟨a,ha,b,hb,hz,le,eq⟩
  · exact Or.inl hz
  right
  apply List.mem_flatMap.mpr
  refine ⟨a,memD.mp ha,List.mem_flatMap.mpr ⟨b,memD.mp hb,?_⟩⟩
  unfold changes
  split
  next hd =>
    have ne : z ≠ a+b := by rintro rfl; exact hz (memD.mpr hd)
    simp [le.lt_of_ne ne, mt memD.mpr hz]
  next hd => exact List.mem_singleton.mpr (eq.resolve_right (mt memD.mp hd))

/-- The next step either leaves the span unchanged, introduces the sum of two
pivots, or drops below a previous pivot sum. -/
theorem next (F : Frame V (D l) S) {f g : ℝ[X]} (hf : f ∈ V) (hg : g ∈ V) :
    ∃ z, Allowed l z ∧ ∃ T, Frame (extend V (f*g)) (D (z::l)) T := by
  by_cases scalar : f.natDegree = 0 ∨ g.natDegree = 0
  · exact ⟨0,Or.inl rfl,S,by rw [redundant hf hg scalar,zero]; exact F⟩
  obtain ⟨T,_,FT,u,ku,du,eq⟩ := F.gate hf hg (by omega) (by omega)
  rw [eq]
  have ha := F.deg _ hf
  have hb := F.deg _ hg
  by_cases olddeg : u.natDegree ∈ D l
  · obtain ⟨w,hw,kw,dw⟩ := FT.reduce ku
    rw [extend_eq hw]
    rcases dw with h|h
    · exact ⟨0,Or.inl rfl,T,by rw [h,zero]; simpa [extend] using FT⟩
    have le : w.natDegree ≤ u.natDegree := by
      by_contra! gt
      have := FT.deg _ hw
      rw [natDegree_sub_eq_right_of_natDegree_lt gt] at this
      exact h this
    refine ⟨w.natDegree,Or.inr ⟨_,ha,_,hb,h,by omega,Or.inr (du ▸ olddeg)⟩,T,?_⟩
    rw [grow]; exact FT.adjoin_new kw h
  · refine ⟨u.natDegree,Or.inr ⟨_,ha,_,hb,olddeg,du.le,Or.inl du⟩,T,?_⟩
    rw [grow]; exact FT.adjoin_new ku olddeg

/-- Every prefix carries its actual pivot set, including degree drops. -/
inductive Trace : List ℕ → Space ℝ → Prop
  | start : Trace [] (initial ℝ)
  | step {l V f g z} (prev : Trace l V) (hf : f ∈ V) (hg : g ∈ V)
      (rule : Allowed l z) (frame : ∃ S, Frame (extend V (f*g)) (D (z::l)) S) :
      Trace (z::l) (extend V (f*g))

theorem Trace.frame (h : Trace l V) : ∃ S, Frame V (D l) S := by
  cases h with
  | start => exact ⟨∅,by simpa [D,basis] using (Frame.initial (K:=ℝ))⟩
  | step _ _ _ _ h => exact h

theorem track (h : Reach m V) : ∃ l, l.length = m ∧ Trace l V := by
  induction h with
  | start => exact ⟨[],rfl,.start⟩
  | step _ hf hg ih =>
    obtain ⟨l,len,tr⟩ := ih
    obtain ⟨_,F⟩ := tr.frame
    obtain ⟨z,ok,frame⟩ := next F hf hg
    exact ⟨z::l,by simp [len],tr.step hf hg ok frame⟩


theorem big_iff : big l m = true ↔ ∃ d ∈ D l, 2^m ≤ 2*d := by
  simp [big,List.any_eq_true,memD]

theorem backwards (h : Allowed l z) (b : big (z::l) (m+1)) : big l m := by
  obtain ⟨d,hd,le⟩ := big_iff.mp b
  rw [pow_succ] at le
  rw [grow,Finset.mem_insert] at hd
  apply big_iff.mpr
  rcases hd with rfl|hd
  · rcases h with he|⟨a,ha,b,hb,_,h, _⟩
    · exact ⟨0,memD.mpr (by simp [basis]),by omega⟩
    rcases le_total a b with h|h
    · exact ⟨b,hb,by omega⟩
    · exact ⟨a,ha,by omega⟩
  · exact ⟨d,hd,by omega⟩

theorem Trace.prune (h : Trace l V) (b : big l l.length) : l ∈ paths l.length := by
  induction h with
  | start => simp [paths]
  | @step l V f g z _ _ _ rule _ ih =>
    rw [List.length_cons] at b ⊢
    rw [paths,List.mem_flatMap]
    exact ⟨l,ih (backwards rule b),List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨z,choice rule,rfl⟩,b⟩⟩

theorem Trace.complete {p : ℝ[X]} (h : Trace l V) (len : l.length = 6)
    (hp : p ∈ V) (deg : p.natDegree = 32) : l.reverse ∈ candidates := by
  obtain ⟨_,F⟩ := h.frame
  have hd : 32 ∈ D l := deg ▸ F.deg _ hp
  have b : big l l.length := big_iff.mpr ⟨32,hd,by rw [len]; decide⟩
  have hm := h.prune b
  rw [len] at hm
  exact List.mem_map.mpr ⟨l,List.mem_filter.mpr ⟨hm,by simpa using memD.mp hd⟩,rfl⟩

theorem complete {p : ℝ[X]} (can : Can 6 p) (deg : p.degree = 32) :
    ∃ l V, Trace l V ∧ p ∈ V ∧ l.reverse ∈ candidates := by
  obtain ⟨V,h,hp⟩ := can.full
  obtain ⟨l,hl,tr⟩ := track h
  exact ⟨l,V,tr,hp,tr.complete hl hp (natDegree_eq_of_degree_eq_some deg)⟩

/-- The chronological list also generated by code/pivots.py. -/
def table : List (List ℕ) := [
    [0, 2, 4, 8, 16, 32],
    [2, 0, 4, 8, 16, 32],
    [2, 3, 4, 8, 16, 32],
    [2, 3, 5, 8, 16, 32],
    [2, 3, 6, 8, 16, 32],
    [2, 4, 0, 8, 16, 32],
    [2, 4, 3, 8, 16, 32],
    [2, 4, 5, 8, 16, 32],
    [2, 4, 6, 8, 16, 32],
    [2, 4, 6, 10, 16, 32],
    [2, 4, 6, 12, 16, 32],
    [2, 4, 8, 0, 16, 32],
    [2, 4, 8, 3, 16, 32],
    [2, 4, 8, 5, 16, 32],
    [2, 4, 8, 6, 16, 32],
    [2, 4, 8, 7, 16, 32],
    [2, 4, 8, 9, 16, 32],
    [2, 4, 8, 10, 16, 32],
    [2, 4, 8, 12, 16, 32],
    [2, 4, 8, 12, 20, 32],
    [2, 4, 8, 12, 24, 32],
    [2, 4, 8, 16, 0, 32],
    [2, 4, 8, 16, 3, 32],
    [2, 4, 8, 16, 5, 32],
    [2, 4, 8, 16, 6, 32],
    [2, 4, 8, 16, 7, 32],
    [2, 4, 8, 16, 9, 32],
    [2, 4, 8, 16, 10, 32],
    [2, 4, 8, 16, 11, 32],
    [2, 4, 8, 16, 12, 32],
    [2, 4, 8, 16, 13, 32],
    [2, 4, 8, 16, 14, 32],
    [2, 4, 8, 16, 15, 32],
    [2, 4, 8, 16, 17, 32],
    [2, 4, 8, 16, 18, 32],
    [2, 4, 8, 16, 20, 32],
    [2, 4, 8, 16, 24, 32],
    [2, 4, 8, 16, 32, 0],
    [2, 4, 8, 16, 32, 3],
    [2, 4, 8, 16, 32, 5],
    [2, 4, 8, 16, 32, 6],
    [2, 4, 8, 16, 32, 7],
    [2, 4, 8, 16, 32, 9],
    [2, 4, 8, 16, 32, 10],
    [2, 4, 8, 16, 32, 11],
    [2, 4, 8, 16, 32, 12],
    [2, 4, 8, 16, 32, 13],
    [2, 4, 8, 16, 32, 14],
    [2, 4, 8, 16, 32, 15],
    [2, 4, 8, 16, 32, 17],
    [2, 4, 8, 16, 32, 18],
    [2, 4, 8, 16, 32, 19],
    [2, 4, 8, 16, 32, 20],
    [2, 4, 8, 16, 32, 21],
    [2, 4, 8, 16, 32, 22],
    [2, 4, 8, 16, 32, 23],
    [2, 4, 8, 16, 32, 24],
    [2, 4, 8, 16, 32, 25],
    [2, 4, 8, 16, 32, 26],
    [2, 4, 8, 16, 32, 27],
    [2, 4, 8, 16, 32, 28],
    [2, 4, 8, 16, 32, 29],
    [2, 4, 8, 16, 32, 30],
    [2, 4, 8, 16, 32, 31],
    [2, 4, 8, 16, 32, 33],
    [2, 4, 8, 16, 32, 34],
    [2, 4, 8, 16, 32, 36],
    [2, 4, 8, 16, 32, 40],
    [2, 4, 8, 16, 32, 48],
    [2, 4, 8, 16, 32, 64]
  ]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem table_check : (candidates.all fun v => table.contains v) = true ∧
    (table.all fun v => candidates.contains v) = true := by
  decide +kernel

theorem in_table {p : ℝ[X]} (h : Trace l V) (len : l.length = 6)
    (hp : p ∈ V) (deg : p.natDegree = 32) : l.reverse ∈ table := by
  simpa using List.all_eq_true.mp table_check.1 l.reverse (h.complete len hp deg)

end MF25.History

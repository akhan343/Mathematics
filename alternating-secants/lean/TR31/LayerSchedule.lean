module
public import TR31.LayerGeometry
public import TR31.LargeCutoff

/-! Enumeration of the two critical counts below the large-format cutoff. -/
@[expose] public section
namespace TR31.Layered

abbrev Job := ℕ × ℕ × ℕ
abbrev Entry := Job × Option Plan

def jobs (p n : ℕ) : List Job :=
  let m := fast n p
  let d := p*(n-p)
  let a := m/(d+1)
  let b := (m+d)/(d+1)
  if a=b then [(p,n,a)] else [(p,n,a),(p,n,b)]

def targets : List Job :=
  (List.range 11).flatMap fun i =>
    let p := 6+i
    (List.range (Large.cutoff p-2*p)).flatMap fun j => jobs p (2*p+j)

theorem mem_targets (p N s : ℕ) (hp : 6 ≤ p) (hn : 2*p ≤ N)
    (h : N < Large.cutoff p) (hs : s=criticalLow p N ∨ s=criticalHigh p N) :
    (p,N,s) ∈ targets := by
  have hu : p < 17 := by
    by_contra! h'
    have : Large.cutoff p = p+p := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' h'
      rfl
    omega
  apply List.mem_flatMap.mpr
  refine ⟨p-6,List.mem_range.mpr (by omega),?_⟩
  dsimp only
  rw [Nat.add_sub_of_le hp]
  apply List.mem_flatMap.mpr
  refine ⟨N-2*p,List.mem_range.mpr (by omega),?_⟩
  rw [Nat.add_sub_of_le hn]
  simp only [jobs,fast_eq,criticalLow,criticalHigh] at hs ⊢
  split <;> simp <;> omega

def inspect (e : Entry) : Bool :=
  match e.2 with
  | none => true
  | some c => accepts e.1.1 (e.1.2.1-e.1.1) e.1.2.2 c

def residue (e : Entry) : Option Job :=
  match e.2 with
  | none => some e.1
  | some _ => none

theorem covered (entries : List Entry) (res : List Job)
    (ht : entries.map Prod.fst = targets) (hr : entries.filterMap residue = res)
    (hi : entries.all inspect)
    (p N s : ℕ) (hp : 6 ≤ p) (hn : 2*p ≤ N)
    (h : N < Large.cutoff p) (hs : s=criticalLow p N ∨ s=criticalHigh p N)
    (hres : (p,N,s) ∉ res) :
    min (N.choose p) (s*(p*(N-p)+1)) ≤ secRank p N s := by
  have hm := mem_targets p N s hp hn h hs
  rw [← ht] at hm
  obtain ⟨⟨j,o⟩,hj,rfl'⟩ := List.mem_map.mp hm
  change j = (p,N,s) at rfl'
  subst j
  cases o with
  | none =>
    rw [← hr] at hres
    exact (hres (List.mem_filterMap.mpr ⟨_,hj,rfl⟩)).elim
  | some c =>
    have hc : accepts p (N-p) s c := List.all_eq_true.mp hi _ hj
    have := sound (by omega) (by omega) hc
    rwa [Nat.add_sub_of_le (by omega : p ≤ N)] at this

end TR31.Layered

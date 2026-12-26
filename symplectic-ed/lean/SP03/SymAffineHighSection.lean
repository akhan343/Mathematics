module
public import SP03.SymAffineHighBlock

/-! Concatenate at most three intervals of the preceding action table.
This handles the small gaps in the ordinary list of degree-five words
and in the selected sextic commutations. -/
@[expose] public section
namespace SP03.SymAffine.High.Dense

structure Section where
  a : ℕ
  n : ℕ
  b : ℕ
  m : ℕ
  c : ℕ
  k : ℕ

namespace Section
variable (s : Section)

def single (a n : ℕ) : Section := ⟨a,n,0,0,0,0⟩
def size := s.n + s.m + s.k
def Fits (r : ℕ) := s.a+s.n≤r ∧ s.b+s.m≤r ∧ s.c+s.k≤r
def loc (i : ℕ) := if i < s.n then s.a+i else if i < s.n+s.m then s.b+(i-s.n)
  else s.c+(i-(s.n+s.m))
def rows (L : List ℕ) :=
  ((L.drop s.a).take s.n ++ (L.drop s.b).take s.m) ++ (L.drop s.c).take s.k

variable {s} {r w i : ℕ} {L : List ℕ}

theorem limit (h : s.Fits r) (hi : i<s.size) : s.loc i < r := by
  unfold Fits at h
  unfold size at hi
  unfold loc
  split_ifs <;> omega

theorem append {a i : ℕ} {u v : List ℕ} (hu : u.length=a) :
    index (u++v) i = if i<a then index u i else index v (i-a) := by
  rw [index,index,index]
  split
  · rw [List.getElem?_append_left (by omega)]
  rw [List.getElem?_append_right (by omega),hu]

theorem at_row (b : Table r w L) (h : s.Fits r) (hi : i<s.size) :
    index (s.rows L) i = index L (s.loc i) := by
  obtain ⟨d₁,e₁⟩ := slice_table b h.1
  obtain ⟨d₂,e₂⟩ := slice_table b h.2.1
  obtain ⟨d₃,e₃⟩ := slice_table b h.2.2
  have v : (((L.drop s.a).take s.n) ++ (L.drop s.b).take s.m).length = s.n+s.m :=
    by rw [List.length_append,d₁.length,d₂.length]
  unfold size at hi
  rw [rows,append v,loc]
  by_cases u : i<s.n+s.m
  · rw [ite_eq_left u,append d₁.length,ite_eq_left u]
    split
    · exact e₁ _ (by omega)
    exact e₂ _ (by omega)
  rw [ite_eq_right u,ite_eq_right (by omega : ¬i<s.n),ite_eq_right u]
  exact e₃ _ (by omega)

theorem table (b : Table r w L) (h : s.Fits r) : Table s.size w (s.rows L) := by
  refine ⟨?_,fun i hi => ?_⟩
  · rw [rows,List.length_append,List.length_append,(slice_table b h.1).1.length,
      (slice_table b h.2.1).1.length,(slice_table b h.2.2).1.length];rfl
  rw [at_row b h hi]
  exact b.good _ (limit h hi)

#print axioms table
end Section
end SP03.SymAffine.High.Dense
end

module
public import SP03.MarkSlots

/-! Check an expanded quadratic once before using its different multiples. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Cut.Verify


structure Batch where
  id : ℕ
  terms : Pairs
  slots : List (ℕ × ℕ × ℕ)

def formOK (B : ℕ → Row) (b : Batch) := decide (qgen B b.id = b.terms)
def slotsOK (tab : ℕ) (b : Batch) :=
  b.slots.all fun t => agrees tab t.1 t.2.1 t.2.2 b.terms
def words (b : Batch) := b.slots.map (fun s => encode (convert s.2.2 b.terms))

variable {K : Type} [CommRing K] {v : ℕ → K} {tab : ℕ} {B : ℕ → Row}

theorem rows_good (l : List Batch) (h : ∀ i, value v (qgen B i)=0)
    (a : l.all (formOK B)=true) (u : l.all (slotsOK tab)=true) :
    ∀ w ∈ l.flatMap words, Good (mon tab v) w := by
  intro w hw
  obtain ⟨b,hb,r⟩ := List.mem_flatMap.mp hw
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp r
  apply good_row
  have e := List.all_eq_true.mp (show b.slots.all _=true from List.all_eq_true.mp u b hb) s hs
  have t := agree tab v s.1 s.2.1 s.2.2 b.terms e
  have z : qgen B b.id=b.terms := of_decide_eq_true (List.all_eq_true.mp a b hb)
  exact t.trans (by rw [← z,h,mul_zero])

end SP03.Series.Gauge.Plane.Pole.Cut.Verify

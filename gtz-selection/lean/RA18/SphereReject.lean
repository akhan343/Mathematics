module
public import RA18.SphereForms
@[expose] public section

/-! An executable integer rejection test for a list of direction walls. -/
open Matrix Finset RA18.NearTetra
noncomputable section
namespace RA18.Sphere
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

abbrev Upper := Matrix Idx Idx ℤ

def halves : Fin 4 → Idx → Idx × Idx :=
  ![![(0,0),(0,1),(0,2)],![(0,1),(1,1),(1,2)],
    ![(0,2),(1,2),(2,2)],![(1,2),(0,2),(0,1)]]

def nextNet (U : Upper) (k : Fin 4) : Upper := Matrix.of fun i j =>
  let p := halves k i
  let q := halves k j
  (U p.1 q.1 + U p.1 q.2 + U p.2 q.1 + U p.2 q.2 + 3) / 4

def Approx (T : Triangle) (M : Mat) (S : ℝ) (U : Upper) : Prop :=
  ∀ i j, S * form M (T i) (T j) ≤ U i j

def Valid (P : Vec → Prop) (T : Triangle) (S : ℝ) (W : List Upper) : Prop :=
  ∀ U ∈ W, ∃ M, Wall P M ∧ Approx T M S U

/-- Positive nets can be forgotten. This does not require their actual
coefficients to be positive. It only loses a possible obstruction. -/
def promising (U : Upper) : Bool :=
  (List.finRange 3).any fun i => (List.finRange 3).any fun j => U i j < 0
def immediate (U : Upper) : Bool :=
  (List.finRange 3).all fun i => (List.finRange 3).all fun j => U i j < 0
def branch (W : List Upper) (k : Fin 4) : List Upper :=
  (W.filter promising).map fun U => nextNet U k

def reject : ℕ → List Upper → Bool
  | 0,W => W.any immediate
  | n+1,W => W.any immediate || (List.finRange 4).all (fun k => reject n (branch W k))

variable {T : Triangle} {v : Vec} {M : Mat} {S : ℝ} {U : Upper}
    {P : Vec → Prop} {W : List Upper} {n : ℕ}

lemma mid_subtri (T : Triangle) (k : Fin 4) (i : Idx) :
    subtri T k i = midPt (T (halves k i).1) (T (halves k i).2) := by
  ext p
  fin_cases k <;> fin_cases i <;> simp [subtri,midPt,halves] <;> ring

lemma form_mid (M : Mat) (u v s t : Vec) :
    form M (midPt u v) (midPt s t) =
    (form M u s + form M u t + form M v s + form M v t)/4 := by
  rw [midPt,midPt,form_scale]
  simp only [form,mulVec_add,add_dotProduct,dotProduct_add]
  ring

lemma round_four (a b c d : ℤ) : (a:ℝ)+b+c+d ≤ 4*(((a+b+c+d+3)/4 : ℤ) : ℝ) := by
  exact_mod_cast (show a+b+c+d ≤ 4*((a+b+c+d+3)/4) by omega)

theorem Approx.child (h : Approx T M S U) (k : Fin 4) :
    Approx (subtri T k) M S (nextNet U k) := by
  intro i j
  rw [mid_subtri,mid_subtri,form_mid]
  let p := halves k i
  let q := halves k j
  change S*((form M (T p.1) (T q.1)+form M (T p.1) (T q.2)+
    form M (T p.2) (T q.1)+form M (T p.2) (T q.2))/4) ≤
      (((U p.1 q.1+U p.1 q.2+U p.2 q.1+U p.2 q.2+3)/4 : ℤ) : ℝ)
  linarith only [h p.1 q.1,h p.1 q.2,h p.2 q.1,h p.2 q.2,
    round_four (U p.1 q.1) (U p.1 q.2) (U p.2 q.1) (U p.2 q.2)]

lemma Valid.child (h : Valid P T S W) (k : Fin 4) :
    Valid P (subtri T k) S (branch W k) := by
  intro U hu
  obtain ⟨V,hv,rfl⟩ := List.mem_map.mp hu
  obtain ⟨N,hn,he⟩ := h V (List.mem_filter.mp hv).1
  exact ⟨N,hn,he.child k⟩

lemma immediate_sound (hs : 0 < S) (hw : Valid P T S W) (hr : W.any immediate=true)
    (hv : Ray T v) (hp : P v) : False := by
  obtain ⟨U,hu,hj⟩ := List.any_eq_true.mp hr
  obtain ⟨M,hm,he⟩ := hw U hu
  have h0 : ∀ i j, U i j < 0 := by simpa [immediate,List.all_eq_true] using hj
  apply (hm v hp).not_gt
  apply hv.negative
  intro i j
  have hh : S*form M (T i) (T j) < 0 :=
    (he i j).trans_lt (by exact_mod_cast h0 i j)
  exact neg_of_mul_neg_right hh hs.le

theorem reject_sound (hs : 0 < S) (hw : Valid P T S W) (hr : reject n W=true)
    (hv : Ray T v) (hp : P v) : False := by
  induction n generalizing T W with
  | zero => exact immediate_sound hs hw hr hv hp
  | succ n ih =>
    rw [reject,Bool.or_eq_true,List.all_eq_true] at hr
    rcases hr with hr|hr
    · exact immediate_sound hs hw hr hv hp
    obtain ⟨k,hk⟩ := hv.subdivide
    exact ih (hw.child k) (hr k (by simp)) hk

def NoDirection (P : Vec → Prop) : Prop :=
  ∀ i j, ∃ (n : ℕ) (S : ℝ) (W : List Upper),
    0 < S ∧ Valid P (root i j) S W ∧ reject n W=true

theorem NoDirection.sound (h : NoDirection P) (hv : v ≠ 0) (hp : P v) : False := by
  obtain ⟨i,j,hv'⟩ := roots hv
  obtain ⟨n,S,W,hs,hw,hr⟩ := h i j
  exact reject_sound hs hw hr hv' hp

/-- Materializing integer coefficients keeps subsequent child evaluations
independent of the ancestor depth. The list representation has a proof
of equality with the simpler function-based checker. -/
abbrev Packed := (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)

def pack (U : Upper) : Packed :=
  ((U 0 0,U 0 1,U 0 2),(U 1 0,U 1 1,U 1 2),(U 2 0,U 2 1,U 2 2))
def unpack (p : Packed) : Upper :=
  !![p.1.1,p.1.2.1,p.1.2.2;p.2.1.1,p.2.1.2.1,p.2.1.2.2;p.2.2.1,p.2.2.2.1,p.2.2.2.2]

lemma unpack_pack (U : Upper) : unpack (pack U)=U := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

def buffered : ℕ → List Packed → Bool
  | 0,L => (L.map unpack).any immediate
  | n+1,L =>
    let W := L.map unpack
    W.any immediate || (List.finRange 4).all (fun k => buffered n ((branch W k).map pack))

lemma buffered_eq (n : ℕ) (L : List Upper) : buffered n (L.map pack)=reject n L := by
  have he : (L.map pack).map unpack=L := by simp [List.map_map,Function.comp_def,unpack_pack]
  induction n generalizing L with
  | zero => rw [buffered,reject,he]
  | succ n ih =>
    rw [buffered,reject,he]
    have aux (V : List Upper) := ih V (by simp [List.map_map,Function.comp_def,unpack_pack])
    simp only [aux]

#print axioms buffered_eq
#print axioms Approx.child
#print axioms reject_sound
#print axioms NoDirection.sound
end RA18.Sphere

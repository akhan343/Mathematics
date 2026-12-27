module
public import MF25.Main

/-! An output-degree bound allowing arbitrarily large intermediate degrees. -/
@[expose] public noncomputable section
namespace MF25
open Polynomial
open scoped Classical
variable {K : Type} [Field K] [Algebra ℚ K] {V W : Space K}
  {p f g u : K[X]} {m r k : ℕ} {D E : Finset ℕ} {S : Finset K}

/-- Adjoin multiples of monic representatives of the specified pivot degrees.
These auxiliary spaces are for counting parameters only. -/
theorem Frame.multiples (F : Frame V D S) (ku : Known S u)
    (T : Finset ℕ) (sub : T ⊆ D) :
    ∃ (W : Space K) (E : Finset ℕ), V ≤ W ∧ D ⊆ E ∧ Frame W E S ∧
      E.card ≤ D.card + T.card ∧
      ∀ i ∈ T, ∃ b ∈ V, b.Monic ∧ b.natDegree = i ∧ u*b ∈ W := by
  induction T using Finset.induction_on with
  | empty => exact ⟨V,D,le_rfl,le_rfl,F,by simp,by simp⟩
  | @insert i T hi ih =>
    obtain ⟨W,E,vw,de,G,cap,mult⟩ := ih ((Finset.subset_insert i T).trans sub)
    obtain ⟨b,hb,mb,db,kb⟩ := F.rep i (sub (Finset.mem_insert_self i T))
    obtain ⟨E',ee,sz,G'⟩ := G.adjoin_any (ku.mul kb)
    refine ⟨_,_,vw.trans (old W (u*b)),de.trans ee,G',?_,?_⟩
    · rw [Finset.card_insert_of_notMem hi]; omega
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨b,hb,mb,db,fresh W (u*b)⟩
    obtain ⟨b',hb',mb',db',wb'⟩ := mult j hj
    exact ⟨b',hb',mb',db',old W (u*b) wb'⟩

/-- Multiplying one monic representative per pivot suffices. -/
theorem Frame.multiply_mem (F : Frame V D S) (hu : u ∈ W)
    (mult : ∀ i ∈ D.erase 0, ∃ b ∈ V, b.Monic ∧ b.natDegree = i ∧ u*b ∈ W)
    {g : K[X]} (hg : g ∈ V) : u*g ∈ W := by
  by_cases zero : g = 0
  · simp [zero]
  have aux : ∃ b ∈ V, b.Monic ∧ b.natDegree = g.natDegree ∧ u*b ∈ W := by
    by_cases z : g.natDegree = 0
    · exact ⟨1,F.one,monic_one,by simp [z],by simpa using hu⟩
    exact mult _ (Finset.mem_erase.mpr ⟨z,F.deg g hg⟩)
  obtain ⟨b,hb,mb,db,wb⟩ := aux
  have hr : u * (g - C g.leadingCoeff * b) ∈ W := by
    rcases cancel zero mb db with eq|lt
    · simp [eq]
    exact F.multiply_mem hu mult (V.sub_mem hg (cmul_mem hb))
  rw [show u*g = u*(g - C g.leadingCoeff*b) + C g.leadingCoeff * (u*b) by ring]
  exact W.add_mem hr (cmul_mem wb)
termination_by g.natDegree

/-- Above the output degree, count both old pivots through the degree of the
chosen factor and the disjoint translate of the positive pivots. -/
theorem translated_pivots {a : ℕ} (high : r < a) (de : D ⊆ E)
    (shift : ∀ i ∈ D.erase 0, a+i ∈ E) :
    above D r + (D.erase 0).card ≤ above E r + above D a := by
  let A := (D.filter fun i => r < i).filter fun i => ¬ a < i
  let B := (D.erase 0).image (a+·)
  have eq : (D.filter fun i => r < i).filter (fun i => a < i) =
      D.filter (fun i => a < i) := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,high.trans h.2⟩,h.2⟩⟩
  have cnt := Finset.card_filter_add_card_filter_not
    (s:=D.filter fun i => r < i) (fun i => a < i)
  rw [eq] at cnt
  have cntA : above D a + A.card = above D r := cnt
  have cntB : B.card = (D.erase 0).card := Finset.card_image_of_injective _
    (fun _ _ h => Nat.add_left_cancel h)
  have dis : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    have low := (Finset.mem_filter.mp hi).2
    obtain ⟨j,hj0,rfl⟩ := Finset.mem_image.mp hj
    have nz := (Finset.mem_erase.mp hj0).1
    omega
  have sub : A ∪ B ⊆ E.filter (fun i => r < i) := by
    intro i hi
    apply Finset.mem_filter.mpr
    rcases Finset.mem_union.mp hi with ha|hb
    · obtain ⟨h,gt⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp ha).1
      exact ⟨de h,gt⟩
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
      exact ⟨shift j hj,by omega⟩
  have bound : (A ∪ B).card ≤ above E r := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis] at bound
  omega

/-- A final factor above the target degree has an additional parameter saving
equal to the number of old high pivots. -/
theorem Frame.high_count (F : Frame V D S)
    (hf : f ∈ V) (hg : g ∈ V) (hp : p ∈ extend V (f*g))
    (deg : p.natDegree = r) (high : r < f.natDegree) :
    ∃ U : Finset K, U.card + above D r + 2 ≤ S.card + 2*D.card ∧ Known U p := by
  have pos : 0 < f.natDegree := by omega
  obtain ⟨T,feeT,u,hu,mu,du,ku,c,eq⟩ := F.factor hf pos
  have FT := F.mono (Finset.subset_union_left (s₁:=S) (s₂:=T))
  obtain ⟨W,E,vw,de,G,sz,mult⟩ := FT.multiples ku (D.erase 0) (Finset.erase_subset _ _)
  have shift : ∀ i ∈ D.erase 0, f.natDegree + i ∈ E := by
    intro i hi
    obtain ⟨b,_,mb,db,wb⟩ := mult i hi
    simpa only [natDegree_mul mu.ne_zero mb.ne_zero,du,db] using G.deg (u*b) wb
  have fg : f*g ∈ W := by
    have ug := FT.multiply_mem (vw hu) mult hg
    rw [eq,add_mul,mul_assoc]
    exact W.add_mem (cmul_mem ug) (cmul_mem (vw hg))
  obtain ⟨v,hv,a,ep⟩ := mem_extend.mp hp
  have pw : p ∈ W := ep.symm ▸ W.add_mem (vw hv) (cmul_mem (c:=a) fg)
  obtain ⟨U,cap,kp⟩ := G.read_low pw deg
  refine ⟨U,?_,kp⟩
  have := Finset.card_union_le S T
  have := fee_count F.zero (F.deg f hf) pos
  have := translated_pivots high de shift
  omega

/-- The logarithmic bound also holds for an overshooting final factor. -/
theorem high_bound (F : Frame V D S) (A : Account r k S.card D)
    (hf : f ∈ V) (hg : g ∈ V) (hp : p ∈ extend V (f*g))
    (deg : p.natDegree = r) (high : r < f.natDegree)
    (ai : AlgebraicIndependent ℚ (fun i : Fin (r+1) => p.coeff i)) :
    ∃ c, 2^c ≤ r^2 ∧ r + 1 ≤ k^2 + 2 + c := by
  obtain ⟨U,cap,ku⟩ := F.high_count hf hg hp deg high
  obtain ⟨c,⟨x,hx,y,_,yx,xr,fx,_⟩,ac⟩ := A.bound
  refine ⟨c,fx.trans (Nat.pow_le_pow_left xr 2),?_⟩
  have := ku.count ai
  have := A.size
  have := above_mono (D:=D) (E:=D) le_rfl xr
  have := fee_count F.zero hx (by omega)
  have add : plain k + k = k^2 := by cases k <;> simp [plain]; ring
  omega

theorem necessary_all (h : ¬ Obstruction (k+1) r) (hr : 1 ≤ r) :
    ∃ c, 2^c ≤ r^2 ∧ r + 1 ≤ k^2 + 2 + c := by
  obtain ⟨K,_,_,p,can,deg,ai⟩ := generic_output h
  obtain ⟨W,hw,hp⟩ := can.full
  cases hw with
  | @step _ V hv f g hf hg =>
    obtain ⟨D,S,F,A⟩ := hv.account hr
    by_cases prev : p ∈ V
    · have := raw_count (m:=k) ⟨k,le_rfl,V,hv,prev⟩ hr ai
      exact ⟨0,by rw [pow_zero]; exact Nat.one_le_pow 2 r hr, this⟩
    by_cases fh : r < f.natDegree
    · exact high_bound F A hf hg hp deg fh ai
    by_cases gh : r < g.natDegree
    · rw [mul_comm f g] at hp
      exact high_bound F A hg hf hp deg gh ai
    exact low_bound F A hf hg hp prev deg (le_of_not_gt fh) (le_of_not_gt gh) ai

theorem covered_log_bound (h : Covered (k+1) r) :
    r ≤ k^2 + 1 + Nat.log 2 (r^2) := by
  by_cases hr : 1 ≤ r
  · obtain ⟨c,fc,b⟩ := necessary_all (fun e => e.blocks h) hr
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) fc
    omega
  omega

theorem upper_log (m : ℕ) :
    d m ≤ (m-1)^2 + 1 + Nat.log 2 ((m^2+1)^2) := by
  have h : Covered m (d m) := (maximum m).1
  by_cases hr : 1 ≤ d m
  · obtain ⟨K,_,_,p,can,_,ai⟩ := generic_output (m:=m) (r:=d m) (fun e => e.blocks h)
    have cap : d m ≤ m^2+1 := by have := raw_count can hr ai; omega
    cases m with
    | zero => simpa using cap
    | succ k =>
      have ρ := Nat.log_mono_right (b:=2) (Nat.pow_le_pow_left cap 2)
      simpa using (covered_log_bound h).trans (Nat.add_le_add_left ρ (k^2+1))
  omega

#print axioms MF25.upper_log
end MF25

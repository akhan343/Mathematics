module
public import MF25.Validity

/-! A gap rule for cancellations at a sparse top pair. -/
@[expose] public section
namespace MF25.Screen
open Polynomial

def gap (l : List ℕ) (z : ℕ) : Bool :=
  match l with
  | c::y::t =>
    if 1 < z ∧ y < z ∧ z < c ∧ t.all (fun i => decide (i < y ∧ 2*i < z)) = true
    then l.any fun i => decide (z = y+i)
    else true
  | _ => true

def exactScan (r : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, s, l => decide (r ∈ l ∧ r+1+high l r ≤ s+l.length)
  | n+1, s, l =>
    viable r s (n+1) l &&
    (exactScan r n s l || pairs l fun a b =>
      (options l a b).any fun z =>
        (decide (n ≠ 0 ∨ r ∈ z::l) && gap l z) &&
          exactScan r n (s + charge l a b z) (z::l))

noncomputable section
variable {K : Type} [Field K] [Algebra ℚ K] {V W : Space K}
  {p f g u Y : K[X]} {l : List ℕ} {y c z r m s n : ℕ} {S : Finset K}

/-- Every relevant polynomial is one multiple of Y plus a short remainder. -/
def Short (V : Space K) (Y : K[X]) (z : ℕ) (p : K[X]) :=
  ∃ v ∈ V, (p - Y*v).natDegree < z

omit [Algebra ℚ K] in
theorem Short.linear (h : Short V Y z p) (h' : Short V Y z u) (a : K) :
    Short V Y z (p+C a*u) := by
  obtain ⟨v,hv,dv⟩ := h
  obtain ⟨w,hw,dw⟩ := h'
  refine ⟨_,V.add_mem hv (cmul_mem (c:=a) hw),?_⟩
  rw [show p + C a*u - Y*(v + C a*w) = (p-Y*v) + C a*(u-Y*w) by ring]
  apply lt_of_le_of_lt (natDegree_add_le _ _)
  apply max_lt dv
  exact lt_of_le_of_lt natDegree_mul_le (by rw [natDegree_C];omega)

theorem small_factor (F : Frame V (c::y::l).toFinset S)
    (tail : ∀ i ∈ l, i < y ∧ 2*i < z) (hY : Y ∈ V) (mY : Y.Monic)
    (dY : Y.natDegree = y) (hf : f ∈ V) (df : f.natDegree < c) (pz : 1 < z) :
    ∃ a : K, 2*(f-C a*Y).natDegree < z := by
  by_cases d : f.natDegree = y
  · refine ⟨f.leadingCoeff,?_⟩
    by_cases nz : f = 0
    · simp [nz];omega
    rcases cancel nz mY (dY.trans d.symm) with e|e
    · rw [e,natDegree_zero];omega
    have h := List.mem_toFinset.mp (F.deg _ (V.sub_mem hf (cmul_mem (c:=f.leadingCoeff) hY)))
    simp only [List.mem_cons] at h
    rcases h with eq|eq|h
    · omega
    · omega
    exact (tail _ h).2
  have h := List.mem_toFinset.mp (F.deg _ hf)
  simp only [List.mem_cons] at h
  have hh := (tail _ ((h.resolve_left (by omega)).resolve_left d)).2
  exact ⟨0,by simpa using hh⟩

theorem short_prod (F : Frame V (c::y::l).toFinset S)
    (tail : ∀ i ∈ l, i < y ∧ 2*i < z) (hY : Y ∈ V) (mY : Y.Monic)
    (dY : Y.natDegree = y) (hf : f ∈ V) (hg : g ∈ V)
    (df : f.natDegree < c) (dg : g.natDegree < c) (pz : 1 < z) :
    Short V Y z (f*g) := by
  obtain ⟨a,da⟩ := small_factor F tail hY mY dY hf df pz
  obtain ⟨b,db⟩ := small_factor F tail hY mY dY hg dg pz
  refine ⟨_,V.sub_mem (V.add_mem (cmul_mem (c:=a) hg) (cmul_mem (c:=b) hf))
    (cmul_mem (c:=a*b) hY),?_⟩
  rw [show f*g-Y*(C a*g+C b*f-C (a*b)*Y)=(f-C a*Y)*(g-C b*Y) by rw [map_mul];ring]
  exact lt_of_le_of_lt natDegree_mul_le (by omega)

set_option maxHeartbeats 600000 in
theorem span_short (F : Frame V (c::y::l).toFinset S)
    (tail : ∀ i ∈ l, i < y ∧ 2*i < z) (hY : Y ∈ V) (mY : Y.Monic)
    (dY : Y.natDegree = y) (pz : 1 < z) (yz : y < z) (zc : z < c)
    (h : Reach m W) (incl : W ≤ V) (hp : p ∈ W) : Short V Y z p := by
  induction h generalizing p with
  | start =>
    obtain ⟨a,b,rfl⟩ := mem_initial.mp hp
    refine ⟨0,V.zero_mem,?_⟩
    rw [mul_zero,sub_zero]
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    exact max_lt (by rw [natDegree_C];omega)
      (lt_of_le_of_lt natDegree_mul_le (by rw [natDegree_C,natDegree_X];omega))
  | @step k W _ f g hf hg ih =>
    have sub : W ≤ V := le_trans (old W (f*g)) incl
    by_cases scalar : f.natDegree = 0 ∨ g.natDegree = 0
    · rw [redundant hf hg scalar] at hp; exact ih sub hp
    obtain ⟨v,hv,a,rfl⟩ := mem_extend.mp hp
    have h := List.mem_toFinset.mp (F.deg _ (incl (fresh W (f*g))))
    rw [natDegree_mul (by intro e;simp [e] at scalar) (by intro e;simp [e] at scalar)] at h
    simp only [List.mem_cons] at h
    have le : f.natDegree + g.natDegree ≤ c := by
      rcases h with h|h|h
      · omega
      · omega
      have := tail _ h;omega
    exact (ih sub hv).linear (short_prod F tail hY mY dY (sub hf) (sub hg)
      (by omega) (by omega) pz) a

theorem gap_sound (F : Frame V l.toFinset S) (h : Reach m V) (hf : f ∈ V)
    (hg : g ∈ V) {T : Finset K} (G : Frame (extend V (f*g)) (z::l).toFinset T) (new : z ∉ l) :
    gap l z = true := by
  cases l with
  | nil => rfl
  | cons c l =>
    cases l with
    | nil => rfl
    | cons y l =>
      rw [gap]
      split
      next cond =>
        obtain ⟨pz,yz,zc,tail⟩ := cond
        simp only [List.all_eq_true,decide_eq_true_eq] at tail
        obtain ⟨Y,hY,mY,dY,_⟩ := F.rep y (by simp)
        obtain ⟨u,hu,_,du,_⟩ := G.rep z (by simp)
        have both : ¬ (f.natDegree = 0 ∨ g.natDegree = 0) := by
          intro e
          rw [redundant hf hg e] at hu
          exact new (du ▸ List.mem_toFinset.mp (F.deg _ hu))
        have hfg := List.mem_toFinset.mp (G.deg _ (fresh V (f*g)))
        rw [natDegree_mul (by intro e;simp [e] at both) (by intro e;simp [e] at both)] at hfg
        simp only [List.mem_cons] at hfg
        have le : f.natDegree + g.natDegree ≤ c := by
          rcases hfg with e|e|e|e
          · omega
          · omega
          · omega
          have := tail _ e;omega
        obtain ⟨v,hv,a,ea⟩ := mem_extend.mp hu
        have short : Short V Y z u := by
          rw [ea]
          exact (span_short F tail hY mY dY pz yz zc h le_rfl hv).linear
            (short_prod F tail hY mY dY hf hg (by omega) (by omega) pz) a
        obtain ⟨w,hw,dw⟩ := short
        have nw : w ≠ 0 := by intro e;simp [e,du] at dw
        have de : (Y*w).natDegree = z := by
          rw [show Y*w = u-(u-Y*w) by ring,
            natDegree_sub_eq_left_of_natDegree_lt (dw.trans_eq du.symm),du]
        rw [natDegree_mul mY.ne_zero nw,dY] at de
        exact List.any_eq_true.mpr ⟨_,List.mem_toFinset.mp (F.deg _ hw),decide_eq_true de.symm⟩
      rfl
theorem exact_certified (h : Tail n V p) (F : Frame V l.toFinset S) (nd : l.Nodup)
    (deg : p.natDegree = r) (ai : AlgebraicIndependent ℚ (fun i : Fin (r+1) => p.coeff i))
    (two : 2 ≤ l.length) (oldProgram : Reach m V) (ss : S.card ≤ s) :
    exactScan r n s l = true := by
  induction n generalizing V l S s m with
  | zero =>
    cases h with
    | done hp =>
      obtain ⟨U,hu,ku⟩ := F.read_low hp deg
      have := ku.count ai
      have := List.toFinset_card_of_nodup nd
      apply decide_eq_true
      refine ⟨List.mem_toFinset.mp (deg ▸ F.deg _ hp),?_⟩
      rw [high_eq nd];omega
  | succ n ih =>
    have card := List.toFinset_card_of_nodup nd
    obtain ⟨cap,x,hx,le⟩ := h.bounds F deg ai (by omega)
    rw [card] at cap
    have vi : viable r s (n+1) l = true := by
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),List.any_eq_true.mpr
        ⟨_,List.mem_toFinset.mp hx,decide_eq_true le⟩⟩
    rw [exactScan,vi,Bool.true_and,Bool.or_eq_true]
    cases h with
    | @step _ _ f g _ hf hg tail =>
      by_cases idle : extend V (f*g) = V
      · rw [idle] at tail
        exact Or.inl (ih tail F nd two oldProgram ss)
      obtain ⟨a,ha,b,hb,pa,ord,v,hv,new,_,T,FT,c⟩ := next F nd hf hg idle
      have pre : n ≠ 0 ∨ r ∈ v::l := by
        by_cases z : n = 0
        · subst n
          cases tail with
          | done hp => exact Or.inr (List.mem_toFinset.mp (deg ▸ FT.deg _ hp))
        exact Or.inl z
      right
      apply List.any_eq_true.mpr
      refine ⟨a,ha,List.any_eq_true.mpr ⟨b,hb,Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true ⟨pa,ord⟩,?_⟩⟩⟩
      exact List.any_eq_true.mpr ⟨v,hv,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true pre,gap_sound F oldProgram hf hg FT new⟩,
        ih tail FT (List.nodup_cons.mpr ⟨new,nd⟩) (by simp; omega) (oldProgram.step hf hg)
          (by omega)⟩⟩

theorem exact_necessary (h : ¬ Obstruction m r) : exactScan r m 0 [1,0] = true := by
  obtain ⟨K,_,_,p,can,deg,ai⟩ := generic_output h
  obtain ⟨V,hv,hp⟩ := can.full
  have t : Tail m (initial K) p := (Tail.done hp).join hv
  have fi : Frame (initial K) [1,0].toFinset ∅ := by
    simpa [Finset.pair_comm] using (Frame.initial (K:=K))
  exact exact_certified t fi (by decide) deg ai (by decide) Reach.start (by simp)

theorem equation_of_scan (h : exactScan r m 0 [1,0] = false) : Obstruction m r := by
  by_contra no
  have := exact_necessary no
  simp [h] at this

end
end MF25.Screen

@[expose] public section
namespace MF25
open Screen
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

theorem six_gap : Obstruction 6 31 :=
  equation_of_scan (by decide +kernel)
theorem seven_gap : Obstruction 7 43 :=
  equation_of_scan (by decide +kernel)
theorem missing43 : ¬ Covered 7 43 := seven_gap.blocks
#print axioms MF25.six_gap
#print axioms MF25.seven_gap
end MF25

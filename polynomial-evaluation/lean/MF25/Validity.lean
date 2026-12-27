module
public import MF25.Screen
public import MF25.Early

/-! Correctness of the finite upper-bound test, including arbitrarily
specialized factors and cancellations. -/
@[expose] public noncomputable section
namespace MF25.Screen
open Polynomial
open scoped Classical
variable {K : Type} [Field K] [Algebra ℚ K] {V : Space K}
  {p f g : K[X]} {l : List ℕ} {a b r R m s n : ℕ} {S : Finset K}

theorem toll_eq (nd : l.Nodup) (a : ℕ) : toll l a = fee l.toFinset a := by
  unfold toll fee slots
  rw [← List.toFinset_card_of_nodup (nd.filter _),List.toFinset_filter]
  simp

theorem high_eq (nd : l.Nodup) (r : ℕ) : high l r = above l.toFinset r := by
  unfold high above
  rw [← List.toFinset_card_of_nodup (nd.filter _),List.toFinset_filter]
  simp

theorem choose {V : Space K} {D : Finset ℕ} {s i j : ℕ}
    (h : ∃ U : Finset K, Frame V D U ∧ U.card ≤ s+i)
    (g : ∃ U : Finset K, Frame V D U ∧ U.card ≤ s+j) :
    ∃ U : Finset K, Frame V D U ∧ U.card ≤ s + min i j := by
  rcases le_total i j with e|e
  · rwa [min_eq_left e]
  · rwa [min_eq_right e]

theorem cost (F : Frame V l.toFinset S) (nd : l.Nodup) (hf : f ∈ V) (hg : g ∈ V)
    {w : K[X]} (hw : w.natDegree ∉ l.toFinset)
    (eq : extend V (f*g) = extend V w)
    (base : ∃ U : Finset K, Frame (extend V (f*g)) (insert w.natDegree l.toFinset) U ∧
      U.card ≤ S.card + fee l.toFinset f.natDegree + fee l.toFinset g.natDegree) :
    ∃ U : Finset K, Frame (extend V (f*g)) (w.natDegree::l).toFinset U ∧
      U.card ≤ S.card + charge l f.natDegree g.natDegree w.natDegree := by
  have slots := F.slot_gate hf hg hw eq
  have e : (l.filter fun i => decide (i < w.natDegree)).length =
      (l.toFinset.filter (· < w.natDegree)).card := by
    rw [← List.toFinset_card_of_nodup (nd.filter _),List.toFinset_filter]
    simp
  rw [List.toFinset_cons]
  unfold charge
  rw [toll_eq nd,toll_eq nd,e]
  rw [add_assoc S.card] at base
  split
  next h =>
    obtain ⟨hl,df,dg,dw⟩ := h
    exact choose (choose base slots) (F.eight_gate hf hg hw eq (by rw [hl]; decide) df dg dw)
  exact choose base slots

theorem next (F : Frame V l.toFinset S) (nd : l.Nodup) (hf : f ∈ V) (hg : g ∈ V)
    (out : extend V (f*g) ≠ V) :
    ∃ a ∈ l, ∃ b ∈ l, 0 < a ∧ a ≤ b ∧ ∃ z ∈ options l a b, z ∉ l ∧ z ≤ a+b ∧
      ∃ U : Finset K, Frame (extend V (f*g)) (z::l).toFinset U ∧
        U.card ≤ S.card + charge l a b z := by
  wlog ord : f.natDegree ≤ g.natDegree generalizing f g
  · rw [mul_comm f g] at out ⊢
    exact this hg hf out (by omega)
  have both : ¬ (f.natDegree = 0 ∨ g.natDegree = 0) :=
    fun e => out (redundant hf hg e)
  obtain ⟨T,cap,FT,u,ku,du,eq⟩ := F.gate hf hg (by omega) (by omega)
  refine ⟨_,List.mem_toFinset.mp (F.deg _ hf),_,List.mem_toFinset.mp (F.deg _ hg),
    by omega,ord,?_⟩
  by_cases hit : u.natDegree ∈ l.toFinset
  · obtain ⟨w,hw,kw,dw⟩ := FT.reduce ku
    rw [extend_eq hw] at eq
    rcases dw with z|new
    · exact False.elim (out (by simpa [z,extend] using eq))
    have lt : w.natDegree < u.natDegree := by
      by_contra! ge
      rcases ge.eq_or_lt with h|h
      · exact new (h ▸ hit)
      have := FT.deg _ hw
      rw [natDegree_sub_eq_right_of_natDegree_lt h] at this
      exact new this
    have hn : w.natDegree ∉ l := mt List.mem_toFinset.mpr new
    have yes := List.mem_toFinset.mp hit
    rw [du] at yes lt
    refine ⟨w.natDegree,by simp [options,yes,lt,hn],hn,lt.le,?_⟩
    exact cost F nd hf hg new eq ⟨T,by rw [eq]; exact FT.adjoin_new kw new,cap⟩
  · have hn : u.natDegree ∉ l := mt List.mem_toFinset.mpr hit
    refine ⟨u.natDegree,by simp [options,← du,hn],hn,du.le,?_⟩
    exact cost F nd hf hg hit eq ⟨T,by rw [eq]; exact FT.adjoin_new ku hit,cap⟩

theorem finalCount (F : Frame V l.toFinset S) (nd : l.Nodup) (hf : f ∈ V)
    (hg : g ∈ V) (pos : 0 < f.natDegree) (hp : p ∈ extend V (f*g))
    (deg : p.natDegree = r) (ai : AlgebraicIndependent ℚ (fun i : Fin (r+1) => p.coeff i)) :
    r + 2 + translated l f.natDegree r ≤ S.card + toll l f.natDegree + 2*l.length := by
  obtain ⟨T,feeT,u,hu,mu,du,ku,c,eq⟩ := F.factor hf pos
  have FT := F.mono (Finset.subset_union_left (s₁:=S) (s₂:=T))
  obtain ⟨W,E,vw,de,G,sz,mult⟩ := FT.multiples ku (l.toFinset.erase 0) (Finset.erase_subset _ _)
  have incl : (l ++ l.map (f.natDegree+·)).toFinset ⊆ E := by
    intro i hi
    rcases List.mem_append.mp (List.mem_toFinset.mp hi) with ha|hb
    · exact de (List.mem_toFinset.mpr ha)
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    by_cases z : j = 0
    · simpa [z] using de (F.deg _ hf)
    obtain ⟨b,_,mb,db,wb⟩ := mult j (Finset.mem_erase.mpr ⟨z,List.mem_toFinset.mpr hj⟩)
    simpa only [natDegree_mul mu.ne_zero mb.ne_zero,du,db] using G.deg (u*b) wb
  have fg : f*g ∈ W := by
    have ug := FT.multiply_mem (vw hu) mult hg
    rw [eq,add_mul,mul_assoc]
    exact W.add_mem (cmul_mem ug) (cmul_mem (vw hg))
  obtain ⟨v,hv,a,ep⟩ := mem_extend.mp hp
  have pw : p ∈ W := by rw [ep]; exact W.add_mem (vw hv) (cmul_mem fg)
  obtain ⟨U,cap,kp⟩ := G.read_low pw deg
  have tr : translated l f.natDegree r ≤ above E r := by
    unfold translated
    rw [← List.card_toFinset,List.toFinset_filter]
    simp only [decide_eq_true_eq]
    exact above_mono incl le_rfl
  have := kp.count ai
  have := Finset.card_union_le S T
  have := Finset.card_erase_add_one F.zero
  have := List.toFinset_card_of_nodup nd
  rw [toll_eq nd]
  omega


theorem last (F : Frame V l.toFinset S) (nd : l.Nodup) (hf : f ∈ V) (hg : g ∈ V)
    (hp : p ∈ extend V (f*g)) (out : p ∉ V) (deg : p.natDegree = r)
    (ai : AlgebraicIndependent ℚ (fun i : Fin (r+1) => p.coeff i))
    (ge : R ≤ r) (ss : S.card ≤ s) : pairs l (finish R s l) = true := by
  wlog ord : f.natDegree ≤ g.natDegree generalizing f g
  · rw [mul_comm f g] at hp
    exact this hg hf hp (by omega)
  have both : ¬ (f.natDegree = 0 ∨ g.natDegree = 0) := by
    intro h
    rw [redundant hf hg h] at hp
    exact out hp
  have pf : 0 < f.natDegree := by omega
  have pg : 0 < g.natDegree := by omega
  obtain ⟨T,cap,FT,u,ku,du,eq⟩ := F.gate hf hg pf pg
  have pos := finalCount F nd hf hg pf hp deg ai
  rw [eq] at hp
  obtain ⟨E,inc,sz,FE⟩ := FT.adjoin_any ku
  obtain ⟨U,hu,ku'⟩ := FE.read_low hp deg
  have := ku'.count ai
  have := above_mono inc (le_refl r)
  have := List.toFinset_card_of_nodup nd
  have ok : r + 1 + high l r ≤ s + toll l f.natDegree + toll l g.natDegree + l.length + 1 := by
    rw [toll_eq nd,toll_eq nd,high_eq nd]; omega
  have al : r ∈ l ∨ r = f.natDegree + g.natDegree ∨
      (f.natDegree + g.natDegree ∈ l ∧ r ≤ f.natDegree + g.natDegree) := by
    by_cases hr : r ∈ l
    · exact Or.inl hr
    right
    rw [← du]
    by_cases hit : u.natDegree ∈ l.toFinset
    · refine Or.inr ⟨List.mem_toFinset.mp hit,?_⟩
      by_contra! lt
      obtain ⟨v,hv,c,hc⟩ := mem_extend.mp hp
      have dv : v = p-C c*u := eq_sub_of_add_eq hc.symm
      have low : (C c*u).natDegree < p.natDegree := by
        have := natDegree_mul_le (p:=C c) (q:=u)
        simp only [natDegree_C] at this
        omega
      have a := F.deg v hv
      rw [dv,natDegree_sub_eq_left_of_natDegree_lt low,deg] at a
      exact hr (List.mem_toFinset.mp a)
    have := (FT.adjoin_new ku hit).deg p hp
    rw [deg, Finset.mem_insert] at this
    exact Or.inl (this.resolve_right (mt List.mem_toFinset.mp hr))
  apply List.any_eq_true.mpr
  refine ⟨_, List.mem_toFinset.mp (F.deg _ hf), List.any_eq_true.mpr
    ⟨_, List.mem_toFinset.mp (F.deg _ hg), Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true ⟨pf,ord⟩,?_⟩⟩⟩
  apply List.any_eq_true.mpr
  refine ⟨r-R,List.mem_range.mpr (by omega),?_⟩
  simp only [Nat.add_sub_of_le ge,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨al,ok⟩,by omega⟩

/-- What remains of a multiplication program after a given prefix. -/
inductive Tail : ℕ → Space K → K[X] → Prop
  | done {V : Space K} {p : K[X]} (hp : p ∈ V) : Tail 0 V p
  | step {n : ℕ} {V : Space K} {f g p : K[X]} (hf : f ∈ V) (hg : g ∈ V)
      (later : Tail n (extend V (f*g)) p) : Tail (n+1) V p

omit [Algebra ℚ K] in
theorem Tail.join (h : Reach m V) (t : Tail n V p) : Tail (m+n) (initial K) p := by
  induction h generalizing n with
  | start => simpa using t
  | step _ hf hg ih =>
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ih (Tail.step hf hg t)

theorem Tail.bounds {D : Finset ℕ} (h : Tail n V p) (F : Frame V D S)
    (deg : p.natDegree = r) (ai : AlgebraicIndependent ℚ (fun i : Fin (r+1) => p.coeff i))
    (two : 2 ≤ D.card) :
    r + 4*n < S.card + D.card + n*(2*D.card+n) ∧ ∃ x ∈ D, r ≤ x*2^n := by
  induction h generalizing D S with
  | done hp =>
    obtain ⟨U,cap,ku⟩ := F.read hp
    have := ku.count ai
    exact ⟨by simp; omega,_,F.deg _ hp,by simp [deg]⟩
  | @step k V f g p hf hg _ ih =>
    have aux : ∃ E T, Frame (extend V (f*g)) E T ∧ D ⊆ E ∧ E.card ≤ D.card+1 ∧
        T.card + 4 ≤ S.card + 2*D.card ∧
        (∀ y ∈ E, ∃ x ∈ D, y ≤ 2*x) := by
      by_cases zero : f.natDegree = 0 ∨ g.natDegree = 0
      · rw [redundant hf hg zero]
        exact ⟨D,S,F,le_rfl,by omega,by omega,fun x hx => ⟨x,hx,by omega⟩⟩
      obtain ⟨T,c,FT,w,kw,dw,eq⟩ := F.gate hf hg (by omega) (by omega)
      rw [eq]
      obtain ⟨E,inc,sz,FE⟩ := FT.adjoin_any kw
      have := fee_count F.zero (F.deg _ hf) (by omega)
      have := fee_count F.zero (F.deg _ hg) (by omega)
      refine ⟨E,T,FE,inc,sz,by omega,?_⟩
      intro y hy
      obtain ⟨u,hu,_,du,_⟩ := FE.rep _ hy
      obtain ⟨v,hv,c,ev⟩ := mem_extend.mp hu
      rw [ev] at du
      have bd := natDegree_add_le v (C c*w)
      have mul := natDegree_mul_le (p:=C c) (q:=w)
      rw [natDegree_C] at mul
      by_cases good : y ≤ 2*v.natDegree
      · exact ⟨_,F.deg _ hv,good⟩
      by_cases large : f.natDegree ≤ g.natDegree
      · exact ⟨_,F.deg _ hg,by omega⟩
      exact ⟨_,F.deg _ hf,by omega⟩
    obtain ⟨E,T,FE,inc,sz,c,growth⟩ := aux
    obtain ⟨bound,y,hy,by'⟩ := ih FE deg ai (two.trans (Finset.card_le_card inc))
    obtain ⟨x,hx,le⟩ := growth y hy
    have := Nat.mul_le_mul_left k (show 2*E.card+k ≤ 2*(D.card+1)+k by omega)
    refine ⟨by nlinarith,x,hx,?_⟩
    rw [pow_succ]
    exact by'.trans ((Nat.mul_le_mul_right (2^k) le).trans_eq (by ring))

theorem certified (h : Tail n V p) (F : Frame V l.toFinset S) (nd : l.Nodup)
    (deg : p.natDegree = r) (ai : AlgebraicIndependent ℚ (fun i : Fin (r+1) => p.coeff i))
    (two : 2 ≤ l.length) (ge : R ≤ r) (ss : S.card ≤ s) : scan R n s l = true := by
  induction n generalizing V l S s with
  | zero =>
    cases h with
    | done hp =>
      obtain ⟨U,hu,ku⟩ := F.read_low hp deg
      have := ku.count ai
      have := List.toFinset_card_of_nodup nd
      apply List.any_eq_true.mpr
      refine ⟨r,List.mem_toFinset.mp (deg ▸ F.deg _ hp),decide_eq_true ⟨ge,?_⟩⟩
      rw [high_eq nd]; omega
  | succ n ih =>
    have card := List.toFinset_card_of_nodup nd
    obtain ⟨cap,x,hx,le⟩ := h.bounds F deg ai (by omega)
    rw [card] at cap
    have vi : viable R s (n+1) l = true := by
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),List.any_eq_true.mpr
        ⟨_,List.mem_toFinset.mp hx,decide_eq_true (ge.trans le)⟩⟩
    rw [scan,vi,Bool.true_and,Bool.or_eq_true]
    cases h with
    | @step _ _ f g _ hf hg tail =>
      by_cases idle : extend V (f*g) = V
      · rw [idle] at tail
        exact Or.inl (ih tail F nd two ss)
      by_cases z : n = 0
      · subst n
        cases tail with
        | done hp =>
          by_cases oldp : p ∈ V
          · exact Or.inl (ih (.done oldp) F nd two ss)
          right
          simpa only [ite_true] using last F nd hf hg hp oldp deg ai ge ss
      obtain ⟨a,ha,b,hb,pa,ord,v,hv,new,_,T,FT,c⟩ := next F nd hf hg idle
      right
      apply List.any_eq_true.mpr
      refine ⟨a,ha,List.any_eq_true.mpr ⟨b,hb,Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true ⟨pa,ord⟩,?_⟩⟩⟩
      simp only [ite_eq_right z]
      exact List.any_eq_true.mpr ⟨v,hv,ih tail FT (List.nodup_cons.mpr ⟨new,nd⟩)
        (by simp; omega) (by omega)⟩

theorem necessary (h : ¬ Obstruction m r) (ge : R ≤ r) : possible m R = true := by
  obtain ⟨K,_,_,p,can,deg,ai⟩ := generic_output h
  obtain ⟨V,hv,hp⟩ := can.full
  have t : Tail m (initial K) p := (Tail.done hp).join hv
  have fi : Frame (initial K) [1,0].toFinset ∅ := by
    simpa [Finset.pair_comm] using (Frame.initial (K:=K))
  exact certified t fi (by decide) deg ai (by decide) ge (by simp)

theorem bound (h : possible m R = false) : d m < R := by
  by_contra! ge
  have := necessary (fun e => e.blocks (maximum m).1) ge
  simp [h] at this

end MF25.Screen

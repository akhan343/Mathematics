module
public import MF25.Growth

/-! Failure of the proposed exact formula at every budget from 19 onwards. -/
@[expose] public noncomputable section
namespace MF25
open Polynomial
open scoped Classical
variable {K : Type} [Field K] [Algebra ℚ K] {V : Space K}
  {p f g : K[X]} {m r k : ℕ} {D : Finset ℕ} {S : Finset K}

theorem raw_count (can : Can m p) (hr : 1 ≤ r)
    (ai : AlgebraicIndependent ℚ (fun i : Fin (r+1) => p.coeff i)) :
    r + 1 ≤ m^2 + 2 := by
  obtain ⟨V,h,hp⟩ := can.full
  obtain ⟨D,S,F,A⟩ := h.account hr
  obtain ⟨U,cap,ku⟩ := F.read hp
  have := ku.count ai
  have := A.size
  have := A.raw
  have eq : plain m + m = m^2 := by cases m <;> simp [plain]; ring
  omega

/-- Even for a cancellation, the old space must have a higher pivot. -/
theorem overshoot_bound (F : Frame V D S) (A : Account r k S.card D)
    (hf : f ∈ V) (hg : g ∈ V) (hp : p ∈ extend V (f*g)) (out : p ∉ V)
    (deg : p.natDegree = r) (high : r < f.natDegree)
    (ai : AlgebraicIndependent ℚ (fun i : Fin (r+1) => p.coeff i)) :
    r + 1 ≤ plain (k+1) := by
  have pg : 0 < g.natDegree := by
    by_contra! hz
    rw [redundant hf hg (Or.inr (by omega))] at hp
    exact out hp
  have pf : 0 < f.natDegree := by omega
  have df := F.deg _ hf
  have prod : (f*g).natDegree = f.natDegree + g.natDegree :=
    natDegree_mul (by intro e; simp [e] at pf) (by intro e; simp [e] at pg)
  have hi : 0 < above D f.natDegree := by
    obtain ⟨v,hv,c,e⟩ := mem_extend.mp hp
    have cz : c ≠ 0 := by
      intro ez
      exact out (by simpa [e,ez] using hv)
    have de := natDegree_C_mul (p:=f*g) cz
    apply above_pos (F.deg v hv)
    by_contra! le
    rw [e,natDegree_add_eq_right_of_natDegree_lt (by omega)] at deg
    omega
  obtain ⟨U,cap,ku⟩ := F.overshoot hf hg hp (by omega)
  have := ku.count ai
  have := fee_count F.zero df pf
  have := A.size
  have := A.raw
  rw [plain_succ]
  omega

/-- No readout coefficient is needed on a pivot above the output degree. -/
theorem Frame.read_low (F : Frame V D S) (hp : p ∈ V) (deg : p.natDegree = r) :
    ∃ U : Finset K, U.card + above D r ≤ S.card + D.card ∧ Known U p := by
  obtain ⟨T,ht,c,hc⟩ := F.encode F.one monic_one (r+1) p hp (Or.inr (by omega))
  have lt : slots D (r+1) (1:K[X]).natDegree ⊂ D.filter fun i => ¬ r < i := by
    rw [natDegree_one]
    refine ⟨?_,fun e => ?_⟩
    · intro i hi
      simp only [slots,Finset.mem_filter] at *
      exact ⟨hi.1,by omega⟩
    · have := e (Finset.mem_filter.mpr ⟨F.zero,by omega⟩)
      simp [slots] at this
  refine ⟨insert c (S ∪ T),?_,?_⟩
  · have := Finset.card_lt_card lt
    have := Finset.card_union_le S T
    have := Finset.card_insert_le c (S ∪ T)
    have := Finset.card_filter_add_card_filter_not (s:=D) (fun i => r < i)
    unfold above
    omega
  · simpa using (hc.mono (Finset.subset_insert c _)).add
      ((known_parameter (Finset.mem_insert_self c (S ∪ T))).mul known_one)

theorem higher_fee_loss {a x : ℕ} (hx : x ∈ D) (ax : a < x) (xr : x ≤ r) :
    above D r < above D a := by
  apply Finset.card_lt_card
  constructor
  · intro i hi
    simp only [Finset.mem_filter] at *
    exact ⟨hi.1,by omega⟩
  · intro sub
    have := (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨hx,ax⟩))).2
    omega

/-- The two factors can only use low pivots. This pays twice for each earlier
high pivot, regardless of the order in which the pivots were obtained. -/
theorem low_bound (F : Frame V D S) (A : Account r k S.card D)
    (hf : f ∈ V) (hg : g ∈ V) (hp : p ∈ extend V (f*g)) (out : p ∉ V)
    (deg : p.natDegree = r) (lf : f.natDegree ≤ r) (lg : g.natDegree ≤ r)
    (ai : AlgebraicIndependent ℚ (fun i : Fin (r+1) => p.coeff i)) :
    ∃ c, 2^c ≤ r^2 ∧ r + 1 ≤ k^2 + 2 + c := by
  have nz : ¬ (f.natDegree = 0 ∨ g.natDegree = 0) := by
    intro z; rw [redundant hf hg z] at hp; exact out hp
  have pf : 0 < f.natDegree := by omega
  have pg : 0 < g.natDegree := by omega
  obtain ⟨T,cost,FT,w,kw,dw,eq⟩ := F.gate hf hg pf pg
  obtain ⟨E,_,card,FE⟩ := FT.adjoin_any kw
  rw [eq] at hp
  obtain ⟨U,cap,ku⟩ := FE.read_low hp deg
  obtain ⟨c,⟨x,hx,_,_,_,xr,fx,_⟩,ac⟩ := A.bound
  have := ku.count ai
  have := A.size
  have := fee_count F.zero (F.deg _ hf) pf
  have := fee_count F.zero (F.deg _ hg) pg
  have := above_mono (D:=D) (E:=D) le_rfl lf
  have := above_mono (D:=D) (E:=D) le_rfl lg
  have add : plain k + k = k^2 := by cases k <;> simp [plain]; ring
  by_cases small : 2*x ≤ r
  · refine ⟨c+1,?_,by omega⟩
    rw [pow_succ]
    have := Nat.pow_le_pow_left small 2
    nlinarith
  refine ⟨c,fx.trans (Nat.pow_le_pow_left xr 2),?_⟩
  by_cases fa : f.natDegree < x
  · have := higher_fee_loss hx fa xr; omega
  by_cases ga : g.natDegree < x
  · have := higher_fee_loss hx ga xr; omega
  have := above_pos (FE.deg w (fresh V w)) (show r < w.natDegree by omega)
  omega

/-- Necessary arithmetic condition on a dense degree above the linear-loss bound. -/
theorem necessary (h : ¬ Obstruction (k+1) r) (hk : 2 ≤ k) (hr : plain (k+1) ≤ r) :
    ∃ c, 2^c ≤ r^2 ∧ k ≤ c + 1 ∧ r ≤ (k+1)^2 + 1 := by
  have sq : plain (k+1) = k^2 + k := by simp [plain]; ring
  have hr1 : 1 ≤ r := by omega
  obtain ⟨K,_,_,p,can,deg,ai⟩ := generic_output h
  have cap := raw_count can hr1 ai
  obtain ⟨W,hw,hp⟩ := can.full
  cases hw with
  | @step _ V hv f g hf hg =>
    obtain ⟨D,S,F,A⟩ := hv.account hr1
    have out : p ∉ V := by
      intro oldp
      obtain ⟨U,hu,ku⟩ := F.read oldp
      have := ku.count ai
      have := A.size
      have := A.raw
      rw [plain_succ] at hr
      omega
    by_cases fh : r < f.natDegree
    · have := overshoot_bound F A hf hg hp out deg fh ai; omega
    by_cases gh : r < g.natDegree
    · rw [mul_comm f g] at hp
      have := overshoot_bound F A hg hf hp out deg gh ai; omega
    obtain ⟨c,fc,b⟩ := low_bound F A hf hg hp out deg (le_of_not_gt fh) (le_of_not_gt gh) ai
    exact ⟨c,fc,by omega,by omega⟩

theorem exp_beats {c : ℕ} (hc : 17 ≤ c) : ((c+2)^2+1)^2 < 2^c := by
  induction c, hc using Nat.le_induction with
  | base => decide
  | succ c hc ih =>
    rw [pow_succ 2 c]
    have grow : 3*((c+1+2)^2+1) ≤ 4*((c+2)^2+1) := by nlinarith
    have := Nat.pow_le_pow_left grow 2
    nlinarith

/-- A single nonzero coefficient equation holds throughout each indicated
fixed-degree output set. -/
theorem equation (hm : 19 ≤ m) (hr : m*(m-1) ≤ r) : Obstruction m r := by
  by_contra h
  cases m with
  | zero => omega
  | succ k =>
    obtain ⟨c,fc,kc,cap⟩ := necessary h (by omega) hr
    have le : (k+1)^2 ≤ (c+2)^2 := Nat.pow_le_pow_left (by omega) _
    have := exp_beats (c:=c) (by omega)
    have := Nat.pow_le_pow_left (show r ≤ (c+2)^2+1 by omega) 2
    omega

theorem noncoverage (hm : 19 ≤ m) (hr : m*(m-1) ≤ r) : ¬ Covered m r :=
  (equation hm hr).blocks

theorem coveredZero (m : ℕ) : Covered m 0 := by
  intro y hy
  apply subset_closure
  refine ⟨C (y (Fin.last 0)),⟨0,Nat.zero_le m,_,Reach.start, mem_initial.mpr
    ⟨y (Fin.last 0),0,by simp⟩⟩,by rw [degree_C hy]; rfl,?_⟩
  intro i
  have eq : i = Fin.last 0 := by apply Fin.ext; simp
  rw [eq]
  exact coeff_C_zero

theorem maximum (m : ℕ) : IsGreatest {r | Covered m r} (d m) := by
  have b : BddAbove {r | Covered m r} := by
    refine ⟨m^2+1, fun r h => ?_⟩
    by_cases hr : 1 ≤ r
    · obtain ⟨K,_,_,p,can,_,ai⟩ := generic_output (m:=m) (r:=r) (fun e => e.blocks h)
      have := raw_count can hr ai
      omega
    · omega
  exact ⟨Nat.sSup_mem ⟨0,coveredZero m⟩ b, fun _ h => le_csSup b h⟩

theorem upper (hm : 19 ≤ m) : d m < m*(m-1) :=
  lt_of_not_ge fun e => noncoverage hm e (maximum m).1

theorem counterexample : d 19 < 342 := upper (m:=19) le_rfl

theorem conjecture_false : ¬ (∀ m : ℕ, 4 ≤ m → d m = m^2 - m) := by
  intro h
  have e : d 19 = 342 := h 19 (by decide)
  exact counterexample.ne e

end MF25

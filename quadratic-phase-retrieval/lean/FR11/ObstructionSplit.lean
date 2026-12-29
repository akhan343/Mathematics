module

public import FR11.ObstructionTopology

/-!
# A zero of an odd continuous test on complementary cubic factors

The proof factors sextics with multiplicities, including roots at infinity. Its
only topological input beyond elementary compactness is connectedness of
spheres in real dimension at least two.
-/
@[expose] public section
noncomputable section
namespace FR11.Sextic

open Finset Polynomial

/-- Coefficientwise continuity on polynomials of degree at most three. -/
def CubicFamily {T : Type} [TopologicalSpace T] (f : T → ℂ[X]) : Prop :=
  (∀ x, (f x).natDegree ≤ 3) ∧ ∀ i, Continuous (fun x => (f x).coeff i)

/-- The value is insensitive to shifting a complex factor from one argument to
the other. This permits a continuous sign on unordered splits. -/
structure SplitTest where
  val : ℂ[X] → ℂ[X] → ℝ
  symm : ∀ f g, val f g = val g f
  move : ∀ c f g, val (C c * f) g = val f (C c * g)
  odd : ∀ f g, val (-f) g = -val f g
  cont : ∀ {T : Type} [TopologicalSpace T] {f g : T → ℂ[X]},
    CubicFamily f → CubicFamily g → Continuous (fun x => val (f x) (g x))

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Net
variable (N : Net V) (B : SplitTest)

def left (d : N.Fact) (s : Block) := C (N.scale d) * facProd (N.factors d) s
def right (d : N.Fact) (s : Block) := facProd (N.factors d) sᶜ

theorem left_right (d : N.Fact) (s : Block) :
    N.left d s * N.right d s = N.p (N.signal d).val := by
  rw [left, right, mul_assoc, facProd_split, ← N.equation]

theorem left_ne (d : N.Fact) (s : Block) : N.left d s ≠ 0 :=
  mul_ne_zero (C_ne_zero.mpr (N.scale_ne d)) (facProd_ne _ _)

theorem right_ne (d : N.Fact) (s : Block) : N.right d s ≠ 0 := facProd_ne _ _

theorem left_family {s : Block} (hs : s ∈ triples) :
    CubicFamily (fun d => N.left d s) := by
  refine ⟨fun d => (natDegree_C_mul_le _ _).trans
    ((facProd_deg _ _).trans (mem_triples.mp hs).le), ?_⟩
  intro i
  simp only [left, coeff_C_mul]
  exact N.scale_cont.mul ((continuous_facProd s i).comp N.factors_cont)

theorem right_family {s : Block} (hs : s ∈ triples) :
    CubicFamily (fun d => N.right d s) := by
  refine ⟨fun d => (facProd_deg _ _).trans (mem_triples.mp (compl_mem hs)).le, ?_⟩
  intro i
  exact (continuous_facProd sᶜ i).comp N.factors_cont

def ink (d : N.Fact) : Color :=
  fun s => (SignType.sign (B.val (N.left d s) (N.right d s)) : ℤ)

theorem ink_compl (d : N.Fact) (s : Block) : N.ink B d sᶜ = N.ink B d s := by
  unfold ink left right
  rw [compl_compl, B.move, B.symm]

theorem ink_relabel {d d' : N.Fact} (h : N.signal d = N.signal d')
    {e : Equiv.Perm Label} (he : ∀ i, key (N.factors d i) = key (N.factors d' (e i)))
    (s : Block) : N.ink B d s = N.ink B d' (s.map e.toEmbedding) := by
  obtain ⟨a,ha⟩ := match_proportional he sᶜ
  have em : sᶜ.map e.toEmbedding = (s.map e.toEmbedding)ᶜ := by
    ext
    simp [mem_map_equiv]
  rw [em] at ha
  have hr : N.right d s = C a * N.right d' (s.map e.toEmbedding) := ha
  have hl : C a * N.left d s = N.left d' (s.map e.toEmbedding) := by
    apply mul_right_cancel₀ (N.right_ne d' (s.map e.toEmbedding))
    rw [mul_comm (C a), mul_assoc, ← hr, N.left_right, N.left_right, h]
  unfold ink
  rw [hr, ← B.move, hl]

theorem ink_neg {d d' : N.Fact} (hy : N.factors d' = N.factors d)
    (hc : N.scale d' = -N.scale d) : N.ink B d' = -N.ink B d := by
  funext s
  simp only [ink, left, right, hy, hc, map_neg, neg_mul, B.odd, Left.sign_neg,
    SignType.coe_neg, Pi.neg_apply]

theorem ink_sq {d : N.Fact} {s : Block}
    (hv : B.val (N.left d s) (N.right d s) ≠ 0) : N.ink B d s ^ 2 = 1 := by
  rcases lt_or_gt_of_ne hv with h | h
  · simp [ink, sign_neg h]
  · simp [ink, sign_pos h]

theorem ink_cont {s : Block} (hs : s ∈ triples)
    (hv : ∀ d, B.val (N.left d s) (N.right d s) ≠ 0) :
    Continuous (fun d => N.ink B d s) := by
  have hc := B.cont (N.left_family hs) (N.right_family hs)
  have h : Continuous fun d => SignType.sign (B.val (N.left d s) (N.right d s)) :=
    continuous_iff_continuousAt.mpr (fun d =>
      (continuousAt_sign_of_ne_zero (hv d)).comp (f := fun x => B.val (N.left x s) (N.right x s)) hc.continuousAt)
  exact (show Continuous (fun x : SignType => (x : ℤ)) from continuous_of_discreteTopology).comp h

theorem perm {d d' : N.Fact} (h : N.signal d = N.signal d') :
    ∃ e : Equiv.Perm Label, ∀ i, key (N.factors d i) = key (N.factors d' (e i)) := by
  apply match_roots (N.scale_ne d) (N.scale_ne d')
  rw [← N.equation, ← N.equation, h]

variable [FiniteDimensional ℝ V]

theorem balance (dim : 2 < Module.finrank ℝ V)
    (hv : ∀ d s, s ∈ triples → B.val (N.left d s) (N.right d s) ≠ 0) (d : N.Fact) :
    total (N.ink B d) = 0 := by
  have cont : Continuous (fun d => total (N.ink B d)) :=
    continuous_finsetSum _ (fun s hs => N.ink_cont B hs (fun d => hv d s hs))
  have same (a b : N.Fact) (h : N.signal a = N.signal b) :
      total (N.ink B a) = total (N.ink B b) := by
    obtain ⟨e, he⟩ := N.perm h
    exact total_relabel e (fun s _ => N.ink_relabel B h he s)
  obtain ⟨g,hg,he⟩ := quotient_down N.signal_cont N.signal_surj cont same
  let : PreconnectedSpace (Sphere V) := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by omega)) _ _)
  obtain ⟨d',_,hy,hc⟩ := N.reverse d
  have hh := ((IsLocallyConstant.iff_continuous _).mpr hg).apply_eq_of_preconnectedSpace
    (N.signal d) (N.signal d')
  rw [he, he, N.ink_neg B hy hc] at hh
  have hh' : total (N.ink B d) = -total (N.ink B d) := by simpa [total] using hh
  omega

theorem rows_equal (dim : 2 < Module.finrank ℝ V)
    (hv : ∀ d s, s ∈ triples → B.val (N.left d s) (N.right d s) ≠ 0)
    (d : N.Fact) (i j : Label) : row (N.ink B d) i = row (N.ink B d) j := by
  let F : N.Fact × Label → ℤ := fun a => row (N.ink B a.1) a.2
  have cont : Continuous F := by
    apply continuous_prod_of_discrete_right.mpr
    intro i
    apply continuous_finsetSum
    intro j _
    apply Continuous.pow
    apply continuous_finsetSum
    intro s hs
    change Continuous (fun a => N.ink B a s * wt i s * wt j s)
    apply Continuous.mul_const
    apply Continuous.mul_const
    exact N.ink_cont B hs (fun t => hv t s hs)
  refine N.mark_invariant dim (F := F) cont ?_ ?_ (d,i) (d,j)
  · intro a b h hy
    obtain ⟨e,he⟩ := N.perm h
    obtain ⟨e',hi,he'⟩ := match_anchor hy e he
    exact (row_relabel e' (fun s _ => N.ink_relabel B h he' s) a.2).trans (by rw [hi])
  · intro a b _ hy hc hij
    dsimp [F]
    rw [N.ink_neg B hy hc, row_neg, hij]

theorem split_zero (dim : 2 < Module.finrank ℝ V) :
    ∃ x : Sphere V, ∃ f g : ℂ[X], f ≠ 0 ∧ g ≠ 0 ∧ f.natDegree ≤ 3 ∧ g.natDegree ≤ 3 ∧
    N.p x.val = f * g ∧ B.val f g = 0 := by
  by_cases hv : ∀ d s, s ∈ triples → B.val (N.left d s) (N.right d s) ≠ 0
  · obtain ⟨x,hx⟩ := (isConnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (show 1 < Module.finrank ℝ V by omega))
      0 (show (0 : ℝ) ≤ 1 by norm_num)).nonempty
    obtain ⟨d,_⟩ := N.signal_surj ⟨x,hx⟩
    exact (unequal_rows (fun s hs => N.ink_sq B (hv d s hs)) (fun s _ => N.ink_compl B d s)
      (N.balance B dim hv d) (N.rows_equal B dim hv d)).elim
  · push Not at hv
    obtain ⟨d,s,hs,h⟩ := hv
    exact ⟨N.signal d,N.left d s,N.right d s,N.left_ne d s,N.right_ne d s,
      (N.left_family hs).1 d,(N.right_family hs).1 d,(N.left_right d s).symm,h⟩

end Net

/-- The coefficient parametrization of all sextics. -/
def sextic : (Fin 7 → ℂ) →ₗ[ℝ] ℂ[X] :=
  (((degreeLT ℂ 7).subtype).comp (degreeLTEquiv ℂ 7).symm.toLinearMap).restrictScalars ℝ

theorem sextic_inj : Function.Injective sextic :=
  Subtype.val_injective.comp (degreeLTEquiv ℂ 7).symm.injective

theorem sextic_deg (x : Fin 7 → ℂ) : (sextic x).natDegree ≤ 6 := by
  have h : (sextic x).degree < (7 : ℕ) := mem_degreeLT.mp ((degreeLTEquiv ℂ 7).symm x).property
  by_cases hz : sextic x = 0
  · simp [hz]
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).mpr h)

/-- The dimension and test obstruction in the full real-linear quotient model. -/
theorem split_obstruction {m : ℕ} (hm : m ≤ 11) (R : ℂ[X] →ₗ[ℝ] Fin m → ℝ) (B : SplitTest) :
    ∃ f g : ℂ[X], f ≠ 0 ∧ g ≠ 0 ∧ f.natDegree ≤ 3 ∧ g.natDegree ≤ 3 ∧
    R (f*g) = 0 ∧ B.val f g = 0 := by
  let S := R.comp sextic
  let N : Net S.ker :=
    ⟨sextic.comp S.ker.subtype, sextic_inj.comp Subtype.val_injective, fun x => sextic_deg x.val⟩
  have hn : 2 < Module.finrank ℝ S.ker := by
    have h := S.finrank_range_add_finrank_ker
    have h' := S.range.finrank_le
    simp [Module.finrank_pi_fintype] at h h'
    omega
  obtain ⟨x,f,g,hf,hg,df,dg,he,hb⟩ := N.split_zero B hn
  exact ⟨f,g,hf,hg,df,dg,he ▸ (show R (N.p x.val) = 0 from x.val.property),hb⟩

end FR11.Sextic

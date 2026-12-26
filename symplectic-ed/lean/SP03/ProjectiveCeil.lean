module
public import SP03.ProjectiveCeilExclusion
public import SP03.ProjectiveCeilMixed

/-! A single-degree rank criterion for the diagonal projective obstruction.
The numerical chart tests are proved. The hypotheses on the homogeneous
relations, conic jets and residue evaluations are displayed in `Graded`. -/
@[expose] public section
noncomputable section
namespace SP03.Series.ProjectiveCeil
open Matrix Module PrimeFiber Gauge.Plane.Pole Polar.Chart PoleVariation
set_option maxHeartbeats 3000000

/-- L encodes degree-five relations. Q reads a coordinate times each quartic
test. The two nullity bounds and the residue evaluations are independent
inputs. No finiteness, counting or lifting assumption on the affine fiber
appears in this criterion. -/
structure Graded (d : Idx 4 → ℂ) (ρ τ : Type) [Fintype τ] where
  g : ℂ ≃+* FieldAt
  L : Matrix ρ τ IntegerRing
  Q : Matrix (Entry 4 × Choice) τ IntegerRing
  upper : finrank Residue (L.map (red 1009)).mulVecLin.ker ≤ 360
  jets : 264 ≤ finrank FieldAt ((L.map (inc 1009)).mulVecLin.ker ⊓
    (Q.map (inc 1009)).mulVecLin.ker : Submodule FieldAt (τ → FieldAt))
  evaluation : ∀ W, Direction d W → ∃ v : τ → FieldAt,
    L.map (inc 1009) *ᵥ v = 0 ∧
    Q.map (inc 1009) *ᵥ v = packed (g.toRingHom.mapMatrix W) (g ∘ test W)
  Y : Fin 96 → Mat 4 Residue
  listed : ∀ i, Listed embed (Y i)
  b : Fin 96 → Choice → Residue
  independent : LinearIndependent Residue b
  v : Fin 96 → τ → Residue
  relations : ∀ i, L.map (red 1009) *ᵥ v i = 0
  values : ∀ i, Q.map (red 1009) *ᵥ v i = packed (Y i) (b i)

variable {ρ τ : Type} [Fintype ρ] [Fintype τ]
  {d : Idx 4 → ℂ} {W : ComplexMat 4}

theorem Graded.hits (T : Graded d ρ τ) (a : Direction d W) (n : ¬ AlgBridge.Sector d W)
    {B : Mat 4 IntegerRing} {x : FieldAt} {h : Entry 4} (u : x ≠ 0)
    (e : T.g.toRingHom.mapMatrix W = x • (inc 1009).mapMatrix B) (w : B h.1 h.2 = 1) :
    ∃ i, ∃ y : Residue, y ≠ 0 ∧ T.Y i = y • (red 1009).mapMatrix B := by
  have high : 264 < finrank FieldAt
      (hold (T.L.map (inc 1009)) (T.Q.map (inc 1009)) ((inc 1009).mapMatrix B) h).mulVecLin.ker := by
    obtain ⟨v,j,k⟩ := T.evaluation _ a
    rw [e] at k
    have f : packed (x • (inc 1009).mapMatrix B) (T.g ∘ test W) =
        packed ((inc 1009).mapMatrix B) (x • (T.g ∘ test W)) := by
      funext i
      simp only [packed,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [f] at k
    have c : (inc 1009).mapMatrix B h.1 h.2 = 1 := by
      change inc 1009 (B h.1 h.2) = 1
      rw [w,map_one]
    refine T.jets.trans_lt (char_zero_gain c j k (smul_ne_zero u ?_))
    intro z
    apply detects a n
    exact funext fun i => T.g.injective ((congrFun z i).trans (map_zero T.g).symm)
  have comp := nullity_compare (hold T.L T.Q B h)
  rw [hold_map,hold_map] at comp
  by_contra fail
  have diff (i) : ∃ j k, T.Y i j k ≠ (red 1009).mapMatrix B j k * T.Y i h.1 h.2 := by
    by_contra! all
    have p : T.Y i = T.Y i h.1 h.2 • (red 1009).mapMatrix B := by
      ext j k
      rw [Matrix.smul_apply,smul_eq_mul,mul_comm,← all]
    refine fail ⟨i,_,?_,p⟩
    intro z
    rw [z,zero_smul] at p
    have r := (listed_clean (T.listed i)).1.minor
    rw [p] at r
    exact r (det_zero (n:=Fin 4))
  have small := (residue_cost T.Y T.b T.v T.relations T.values T.independent diff).trans T.upper
  exact (Nat.lt_irrefl 360) ((Nat.add_lt_add_right (high.trans_le comp) 96).trans_le small)

theorem Graded.chart (T : Graded d ρ τ) : ChartTest d := by
  intro W a
  by_cases n : AlgBridge.Sector d W
  · exact Or.inl n
  right
  have ne : T.g.toRingHom.mapMatrix W ≠ 0 := fun e =>
    a.nz (Matrix.map_injective T.g.injective (e.trans (map_zero T.g.toRingHom.mapMatrix).symm))
  obtain ⟨i,j,B,u,w,e⟩ := PrimeFiber.normalize ne
  obtain ⟨r,y,v,f⟩ := T.hits a n (h:=(i,j)) u e w
  obtain ⟨l,t⟩ := listed_clean (T.listed r)
  rw [f] at l
  rw [f,transpose_smul] at t
  have down {Y : Mat 4 Residue} (s : Clean (y • Y)) : Clean Y := by
    have c := s.scale (inv_ne_zero v)
    rwa [inv_smul_smul₀ v] at c
  refine ⟨separate T.g u e (down l), separate (B:=Bᵀ) T.g u ?_ (down t)⟩
  exact (congrArg Matrix.transpose e).trans (transpose_smul _ _)

theorem Graded.conic (T : Graded d ρ τ) (a : AlgebraicIndependent ℚ d) :
    ConicPoles d := polar_test a T.chart

#print axioms Graded.hits
#print axioms Graded.chart
#print axioms Graded.conic
end SP03.Series.ProjectiveCeil
end

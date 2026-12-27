module
public import Transfer.Merge
public import Transfer.Program
public import Transfer.Formula

/-! Remove the first eight redundant parameters. The first register
added is X². Modulo quadratics, the next product is an arbitrary
linear combination of X³ and X⁴, including both degenerate cases. -/
@[expose] public section
namespace MF25.QE.Compact
open Polynomial Merge Program

variable {m r : ℕ} {V : Space ℝ}
noncomputable def gate (a b : ℝ) : ℝ[X] := (C a * X + C b * (X*X)) * (X*X)

theorem in_quad (a b c : ℝ) : C a + C b * X + C c * (X*X) ∈ quad :=
  mem_extend.mpr ⟨_,mem_initial.mpr ⟨a,b,rfl⟩,c,rfl⟩

theorem gate_reach (a b : ℝ) : Reach 2 (extend quad (gate a b)) :=
  quad_reach.step (by simpa using in_quad 0 a b) (fresh _ _)

theorem seed (h : Reach 2 V) : ∃ a b, V ≤ extend quad (gate a b) := by
  cases h with
  | @step _ W prev f g hf hg =>
    have e := first prev

    obtain ⟨p,hp,c,rfl⟩ := mem_extend.mp (e hf)
    obtain ⟨q,hq,f,rfl⟩ := mem_extend.mp (e hg)
    obtain ⟨a,b,rfl⟩ := mem_initial.mp hp
    obtain ⟨d,k,rfl⟩ := mem_initial.mp hq
    refine ⟨b*f+c*k,c*f,sup_le (e.trans (old _ _)) ((Submodule.span_singleton_le_iff_mem ..).mpr ?_)⟩
    refine mem_extend.mpr ⟨_,in_quad (a*d) (a*k+b*d) (a*f+b*k+c*d),1,?_⟩
    unfold gate
    simp only [map_add,map_mul,map_one]
    ring

abbrev size : ℕ → ℕ
  | 0 => 2
  | n+1 => size n + ((n+4)+(n+4))

def regs : (n : ℕ) → Fin (n+4) → U (Fin (size n))
  | 0 => ![(U.C (.var (0 : Fin 2))*U.X + U.C (.var (1 : Fin 2))*(U.X*U.X)) * (U.X*U.X),U.X*U.X,1,U.X]
  | n+1 => Program.next (regs n)

theorem seed_span (v : Fin (size 0) → ℝ) :
    span (regs 0) v = extend quad (gate (v (0 : Fin 2)) (v (1 : Fin 2))) := by
  have h : Set.range (fun i => U.eval v (regs 0 i)) =
      insert (gate (v (0 : Fin 2)) (v (1 : Fin 2))) (insert (X*X) ({1,X} : Set ℝ[X])) := by
    ext f
    simp [regs, Fin.exists_fin_succ,gate,eq_comm]
  rw [span,h,Submodule.span_insert,Submodule.span_insert,Submodule.span_insert,
    quad,initial,extend,extend]
  rw [sup_comm,sup_comm (Submodule.span ℝ {(X:ℝ[X])*X})]

/-- Canonical spans are reachable. Every other span is contained in one. -/
theorem sound (m : ℕ) (v : Fin (size m) → ℝ) : Reach (m+2) (span (regs m) v) := by
  induction m with
  | zero => rw [seed_span]; exact gate_reach _ _
  | succ m ih =>
    rw [regs,span_next]
    exact (ih _).step (lin_mem v _ _ _) (lin_mem v _ _ _)

theorem complete (h : Reach (m+2) V) : ∃ v, V ≤ span (regs m) v := by
  induction m generalizing V with
  | zero =>
    obtain ⟨a,b,le⟩ := seed h
    refine ⟨![a,b],?_⟩
    rw [seed_span]; exact le
  | succ m ih =>
    cases h with
    | @step _ W prev f g hf hg =>
      obtain ⟨v,hv⟩ := ih prev
      obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hv hf)
      obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hv hg)
      refine ⟨Fin.append v (Fin.append a b),?_⟩
      rw [regs,span_next,left,right,eval_lin,eval_lin,append_old]
      simp only [Function.comp_apply,Fin.append_right,Fin.append_left]
      rw [ha,hb]
      exact sup_le_sup_right hv _

abbrev count (n : ℕ) := size n + (n+4)
theorem saved (n : ℕ) : count n + 8 = slots (n+2) := by
  have h : size n + 8 = inputs (n+2) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [size,inputs]; omega
  unfold count slots
  omega

def circuit (n : ℕ) : U (Fin (count n)) :=
  Program.lin (regs n) (Fin.castAdd (n+4)) (Fin.natAdd (size n))

theorem universal (n : ℕ) (p : ℝ[X]) :
    Can (n+2) p ↔ ∃ v, U.eval v (circuit n) = p := by
  constructor
  · intro h
    obtain ⟨V,hV,hp⟩ := h.full
    obtain ⟨v,hv⟩ := complete hV
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hv hp)
    refine ⟨Fin.append v c,?_⟩
    rw [circuit,eval_lin,append_old]
    simp only [Fin.append_right]; exact hc
  · rintro ⟨v,rfl⟩
    exact ⟨_,le_rfl,_,sound n _,lin_mem v _ _ _⟩

def attained (n r : ℕ) : Tree (Fin (r+1)) Bool :=
  engine.projectMany (count n) (matchRows (circuit n) r)

theorem eval_attained (n r : ℕ) (y : Vec r) :
    Tree.eval y (attained n r) = true ↔ y ∈ outputs (n+2) r := by
  rw [attained,Engine.eval_projectMany]
  simp only [eval_matchRows]
  constructor
  · rintro ⟨v,h,he⟩
    exact ⟨_,(universal n _).mpr ⟨v,rfl⟩,h,he⟩
  · rintro ⟨p,hp,h,he⟩
    obtain ⟨v,rfl⟩ := (universal n p).mp hp
    exact ⟨v,h,he⟩

def check (m r : ℕ) : Bool :=
  match m with
  | 0 => covers 0 r
  | 1 => covers 1 r
  | n+2 => !anyPoint (attained n r).hole

theorem check_iff (m r : ℕ) : check m r = true ↔ Covered m r := by
  match m with
  | 0 => exact covers_iff _ _
  | 1 => exact covers_iff _ _
  | n+2 =>
    have h : {v | Tree.eval v (attained n r) = true} = outputs (n+2) r :=
      Set.ext (eval_attained n r)
    rw [covered_iff_dense,← h,Tree.dense_iff,← anyPoint_iff,check]
    simp

def compute (m : ℕ) := Nat.findGreatest (fun r => check m r = true) (m^2+1)

theorem compute_eq (m : ℕ) : compute m = d m := by
  have h := formula_eq_d m
  rw [compute,Nat.findGreatest_eq_iff]
  rw [formula,Nat.findGreatest_eq_iff] at h
  simp only [check_iff]
  simpa only [covers_iff] using h

#print axioms MF25.QE.Compact.check_iff
#print axioms MF25.QE.Compact.compute_eq
end MF25.QE.Compact

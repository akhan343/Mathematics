module
public import FR11.GridComplete

/-! # An executable grid verifier, with correctness and completeness proofs -/

@[expose] public section
namespace FR11.Grid
open Certificate

variable {d m n : ℕ} {A : Tables d m}

def decode (n : ℕ) (x : Fin d → Fin (n+n+1)) : Lattice d :=
  fun i => ((x i).val : ℤ) - n

theorem covers {u : Lattice d} (h : onCube n u) : ∃ x, decode n x = u := by
  have hi (i : Fin d) := abs_le.mp (h.1 i)
  refine ⟨fun i => ⟨(u i + n).toNat,by have := hi i; omega⟩,?_⟩
  funext i
  simp only [decode]
  have := hi i
  omega

def verify (A : Tables d m) (n : ℕ) : Bool :=
  decide (∀ x y : Fin d → Fin (n+n+1),
    ((∃ i, |decode n x i| = (n : ℤ)) ∧ (∃ i, |decode n y i| = (n : ℤ))) →
      ∃ a, 2 * (n : ℤ) * mass A a < |value A (decode n x) (decode n y) a|)

theorem decode_bounds (x : Fin d → Fin (n+n+1)) (i : Fin d) :
    |decode n x i| ≤ (n : ℤ) := by
  rw [abs_le,decode]
  have := (x i).isLt
  omega

theorem verify_iff : verify A n = true ↔ Passes A n := by
  rw [verify,decide_eq_true_eq]
  constructor
  · intro h u v hu hv
    obtain ⟨x,rfl⟩ := covers hu
    obtain ⟨y,rfl⟩ := covers hv
    exact h x y ⟨hu.2,hv.2⟩
  · rintro h x y ⟨hx,hy⟩
    exact h _ _ ⟨decode_bounds x,hx⟩ ⟨decode_bounds y,hy⟩

theorem criterion (hd : 0 < d) :
    minimum ℝ d ≤ m ↔ ∃ A : Tables d m, (∀ a i j, A a i j = A a j i) ∧
      ∃ n : ℕ, 0 < n ∧ verify A n = true := by
  simp only [verify_iff,feasible hd]

example : verify (d := 1) (m := 1) (fun _ _ _ => 1) 3 = true := by decide +kernel
example : verify (d := 1) (m := 1) (fun _ _ _ => 1) 2 = false := by decide +kernel

#print axioms verify_iff
#print axioms criterion
end FR11.Grid

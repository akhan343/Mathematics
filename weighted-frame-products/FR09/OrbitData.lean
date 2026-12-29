module
public import FR09.Orbit
public import FR09.Bits

@[expose] public section
namespace FR09.Orbit

structure Input where
  d : ℕ
  k : ℕ
  D : ℕ
  E : ℕ
  labels : ℕ → ℕ
  ar : ℕ → ℤ
  ai : ℕ → ℤ
  br : ℕ → ℤ
  bi : ℕ → ℤ
  A : ℕ → ℕ → ℤ
  B : ℕ → ℕ → ℤ
  s : ℕ → ℕ
  im : ℕ → Bool
  -- For each nonzero shift t, a pair of readout indices and the
  -- multiplier carrying their common shift to t or -t.
  reIdx : ℕ → ℕ
  imIdx : ℕ → ℕ
  unit : ℕ → ℕ

namespace Input
variable (v : Input) [NeZero v.d]

noncomputable def a (i : Group v.d) : ℂ :=
  ((v.ar (v.labels i.val) : ℂ) + (v.ai (v.labels i.val) : ℂ) * Complex.I) / v.D
noncomputable def b (i : Group v.d) : ℂ :=
  ((v.br (v.labels i.val) : ℂ) + (v.bi (v.labels i.val) : ℂ) * Complex.I) / v.D
noncomputable def AA (i : Group v.d) (j : Fin v.k) : ℝ := (v.A (v.labels i.val) j.val : ℝ) / v.E
noncomputable def BB (i : Group v.d) (j : Fin v.k) : ℝ := (v.B (v.labels i.val) j.val : ℝ) / v.E
def shift (i : Fin v.k) : Group v.d := v.s i.val
def imag (i : Fin v.k) := v.im i.val

end Input
end FR09.Orbit

module
public import SP03.SymAffineBorder

/-! The first invariant factor of every retained quartic and quintic.
The numerical checks scan consecutive stretches of the lists, avoiding
repeated lookup in the large arrays. -/
@[expose] public section
namespace SP03.SymAffine.High
open SymHidden
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
set_option Elab.async false

def slice (a : Array ℕ) (start n : ℕ) :=
  (a.toList.drop start).take n

def headCheck (m n i : ℕ) :=
  (slice Words.low (1569+m) (n-m)).all fun w => w % 4096 == 64*i

def nextCheck (a : Array ℕ) (m n b r c : ℕ) :=
  ((slice a m (n-m)).zip (slice Words.low b (n-m))).all fun z => z.1 == r*z.2+c

theorem head5 : headCheck 0 6 6 = true := by decide +kernel
theorem head4 : headCheck 6 199 5 = true := by decide +kernel
theorem head3 : headCheck 199 434 4 = true := by decide +kernel
theorem head2 : headCheck 434 714 3 = true := by decide +kernel
theorem head1 : headCheck 714 1042 2 = true := by decide +kernel
theorem head0 : headCheck 1042 1421 1 = true := by decide +kernel
theorem headLow : headCheck 1421 1854 0 = true := by decide +kernel

theorem five1 : nextCheck Words.low 0 148 2463 1 2 = true := by decide +kernel
theorem five0 : nextCheck Words.low 148 1569 1569 1 1 = true := by decide +kernel
theorem six0 : nextCheck Words.high 0 220 1349 64 1 = true := by decide +kernel

#print axioms head0
#print axioms five0
#print axioms six0
end SP03.SymAffine.High
end

import Mathlib

/-!
# The diagonal Ramsey number conjecture recorded in OEIS A120414

Source: https://oeis.org/A120414 (Jeff Boscole, OEIS Foundation, CC BY-SA 4.0)
Credit: @saphitv

The conjecture identifies the sequence given by the ceiling formula with the
diagonal two-colour Ramsey numbers. A clique in the complement of a simple
graph is an independent set in the original graph.
-/

namespace OMA.S_oeis_a120414

/-- The proposed value at index `n`. The exponent is signed, since it is −1 at index 2. -/
def proposed (n : ℕ) : ℕ :=
  if n ≤ 1 then n
  else ⌈(3 / 2 : ℚ) ^ ((n : ℤ) - 3) * (n : ℚ) * ((n : ℚ) - 1)⌉₊

example : proposed 0 = 0 := by norm_num [proposed]
example : proposed 1 = 1 := by norm_num [proposed]
example : proposed 2 = 2 := by norm_num [proposed]
example : proposed 3 = 6 := by norm_num [proposed]
example : proposed 4 = 18 := by norm_num [proposed]
example : proposed 5 = 45 := by norm_num [proposed]
example : proposed 6 = 102 := by norm_num [proposed]
example : proposed 7 = 213 := by norm_num [proposed]
example : proposed 8 = 426 := by norm_num [proposed]
example : proposed 9 = 821 := by norm_num [proposed]
example : proposed 10 = 1538 := by norm_num [proposed]
end OMA.S_oeis_a120414

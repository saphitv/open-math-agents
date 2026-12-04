import Mathlib
namespace BSDLowRank
/-- Fermat's theorem for exponent three classifies every affine rational point
on a scaled model of the Fermat cubic. -/
theorem cubic_coordinates (t x y : ℚ) (ht : t ≠ 0)
    (h : y ^ 2 = x ^ 3 - 432 * t ^ 6) :
    x = 12 * t ^ 2 ∧ (y = 36 * t ^ 3 ∨ y = -(36 * t ^ 3)) := by
  have hx : x ≠ 0 := by
    rintro rfl
    have hpos : 0 < t ^ 6 := by positivity
    norm_num at h
    nlinarith [sq_nonneg y]
  have heq : (36 * t ^ 3 + y) ^ 3 + (36 * t ^ 3 - y) ^ 3 = (6 * t * x) ^ 3 := by
    linear_combination (216 * t ^ 3) * h
  have hy : y = 36 * t ^ 3 ∨ y = -(36 * t ^ 3) := by
    by_cases ha : 36 * t ^ 3 + y = 0
    · exact Or.inr (by linarith)
    by_cases hb : 36 * t ^ 3 - y = 0
    · exact Or.inl (by linarith)
    exact False.elim ((fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree)
        _ _ _ ha hb (mul_ne_zero (mul_ne_zero (by norm_num) ht) hx) heq)
  refine ⟨(show Odd 3 by decide).pow_injective ?_, hy⟩
  rcases hy with rfl | rfl <;> linear_combination -h

#print axioms cubic_coordinates
end BSDLowRank

import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace BSDLowRank
def quarticCurve (t : ℚ) : WeierstrassCurve ℚ := ⟨0,0,0,-4*t^4,0⟩
/-- The field of Gaussian rationals in its two-coordinate presentation. -/
abbrev GaussianQ := QuadraticAlgebra ℚ (-1) 0

instance : Fact (∀ q : ℚ, q^2 ≠ -1 + 0*q) := ⟨fun q => by nlinarith [sq_nonneg q]⟩

open WeierstrassCurve.Affine

/-- If a point of the congruent-number-two curve is a double, its first
coordinate and its translate by the leftmost root are both squares. -/
theorem double_x_squares (t : ℚ)
    {P : ((quarticCurve t).baseChange GaussianQ).toAffine.Point} {x y : GaussianQ}
    {h : ((quarticCurve t).baseChange GaussianQ).toAffine.Nonsingular x y}
    (hd : 2 • P = .some x y h) : IsSquare x ∧ IsSquare (x + 2 * (t : GaussianQ)^2) := by
  let E := ((quarticCurve t).baseChange GaussianQ).toAffine
  cases P with
  | zero =>
    change (2 : ℕ) • (0 : E.Point) = _ at hd
    rw [two_nsmul, zero_add] at hd
    exact (Point.some_ne_zero h hd.symm).elim
  | some u v hP =>
    rw [two_nsmul] at hd
    by_cases hv : v = E.negY u v
    · rw [Point.add_self_of_Y_eq hv] at hd
      exact (Point.some_ne_zero h hd.symm).elim
    rw [Point.add_of_Y_ne hv] at hd
    have hX := (Point.some.inj hd).1
    change E.addX u u (E.slope u u v v) = x at hX
    rw [E.slope_of_Y_ne rfl hv] at hX
    have hv0 : v ≠ 0 := by
      intro hz
      apply hv
      simp [E, negY, quarticCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map, hz]
    have hEq : v^2 = u^3 - 4*(t:GaussianQ)^4*u := by
      simpa [quarticCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map, sub_eq_add_neg]
        using (equation_iff _ _).mp hP.1
    have hdbl : x = ((3*u^2 - 4*(t:GaussianQ)^4)/(2*v))^2 - u - u := by
      simpa [E, addX, negY, quarticCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map,
        sub_eq_add_neg, two_mul] using hX.symm
    have hv2 : 2*v ≠ 0 := mul_ne_zero (by norm_num) hv0
    have hcleared :
        x * (2*v)^2 = (3*u^2 - 4*(t:GaussianQ)^4)^2 - (u+u) * (2*v)^2 := by
      rw [hdbl, div_pow, sub_mul, sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ hv2)]
      ring
    constructor
    · refine ⟨(u^2 + 4*(t:GaussianQ)^4)/(2*v), ?_⟩
      rw [← sq, div_pow, eq_div_iff (pow_ne_zero _ hv2)]
      linear_combination hcleared - 8*u*hEq
    · refine ⟨((u+2*(t:GaussianQ)^2)^2-8*(t:GaussianQ)^4)/(2*v), ?_⟩
      rw [← sq, div_pow, eq_div_iff (pow_ne_zero _ hv2)]
      linear_combination hcleared + (8*(t:GaussianQ)^2-8*u)*hEq

#print axioms double_x_squares
end BSDLowRank

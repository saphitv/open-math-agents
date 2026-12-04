import Mathlib

namespace BSD5077

abbrev E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 1, -7, 6⟩

open WeierstrassCurve.Affine

private theorem doubling_denominator {x y : ℚ} (h : E.Nonsingular x y) :
    4*x^3 - 28*x + 25 = (2*y + 1)^2 := by
  have eq : y^2 + y = x^3 - 7*x + 6 := by
    simpa [WeierstrassCurve.Affine.equation_iff, E, sub_eq_add_neg] using h.1
  nlinarith

/-- The x-coordinate of an affine double satisfies the duplication quartic. -/
theorem quartic_of_double (Q : E.Point) {t w : ℚ} {h : E.Nonsingular t w}
    (hd : (2 : ℕ) • Q = Point.some t w h) :
    ∃ x : ℚ, x^4 + 14*x^2 - 50*x + 49 = t * (4*x^3 - 28*x + 25) := by
  cases Q with
  | zero =>
    change (2 : ℕ) • (0 : E.Point) = _ at hd
    rw [two_nsmul, zero_add] at hd
    exact (Point.some_ne_zero h hd.symm).elim
  | some x y hy =>
    rw [two_nsmul] at hd
    by_cases hv : y = E.negY x y
    · rw [Point.add_self_of_Y_eq hv] at hd
      exact (Point.some_ne_zero h hd.symm).elim
    · rw [Point.add_of_Y_ne hv] at hd
      have ht := (Point.some.inj hd).1
      change E.addX x x (E.slope x x y y) = t at ht
      have hz : 2*y + 1 ≠ 0 := by
        intro he
        apply hv
        simp [WeierstrassCurve.Affine.negY]
        linarith
      rw [E.slope_of_Y_ne rfl hv] at ht
      simp [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY] at ht
      rw [show y - (-y - 1) = 2*y + 1 by ring] at ht
      field_simp [hz] at ht
      have hden := doubling_denominator hy
      refine ⟨x, ?_⟩
      linear_combination ht + (t + 2*x) * hden.symm

/-- If the cubic has no rational root, doubling has trivial kernel. -/
theorem two_zsmul_eq_zero_imp
    (hden : ∀ x : ℚ, 4*x^3 - 28*x + 25 ≠ 0) (Q : E.Point)
    (hQ : (2 : ℤ) • Q = 0) : Q = 0 := by
  cases Q with
  | zero => rfl
  | some x y h =>
    have hv : y ≠ E.negY x y := by
      intro he
      simp [WeierstrassCurve.Affine.negY] at he
      apply hden x
      rw [doubling_denominator h, show 2*y + 1 = 0 by linarith]
      norm_num
    rw [two_zsmul, Point.add_of_Y_ne hv] at hQ
    exact (Point.some_ne_zero _ hQ).elim

end BSD5077

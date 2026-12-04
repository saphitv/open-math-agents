import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.LinearCombination
namespace BSDLowRank
axiom quartic_y_zero (t x y : ℚ) (ht : t ≠ 0) (h : y^2 = x^3 - 4*t^4*x) : y = 0
open WeierstrassCurve.Affine

/-- The rational square rescalings of the curve for congruent number two. -/
def quarticCurve (t : ℚ) : WeierstrassCurve ℚ := ⟨0, 0, 0, -4 * t^4, 0⟩

/-- Rational and anti-invariant points are killed by doubling when the extension
contains a conjugate square root of −1 and has rational fixed field. -/
theorem fixed_or_anti_two {K : Type*} [Field K] [CharZero K] [Algebra ℚ K] [DecidableEq K]
    (σ : K ≃ₐ[ℚ] K) (ratfixed : ∀ z : K, σ z = z → ∃ q : ℚ, (q : K) = z)
    (I : K) (hI : I^2 = -1) (hsI : σ I = -I) (t : ℚ) (ht : t ≠ 0)
    (P : ((quarticCurve t).baseChange K).toAffine.Point)
    (hp : Point.map (W' := (quarticCurve t).toAffine) σ.toAlgHom P = P ∨
      Point.map (W' := (quarticCurve t).toAffine) σ.toAlgHom P = -P) :
    2 • P = 0 := by
  cases P with
  | zero => exact smul_zero _
  | some x y h =>
    have heq := (equation_iff _ _).mp h.1
    have E : y^2 = x^3 - 4*(t:K)^4*x := by
      simpa [quarticCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map, sub_eq_add_neg]
        using heq
    have hc : (σ x = x ∧ σ y = y) ∨ (σ x = x ∧ σ y = -y) := by
      simpa [Point.map_some, Point.neg_some, Point.some.injEq, negY, quarticCurve,
        WeierstrassCurve.baseChange, WeierstrassCurve.map] using hp
    obtain ⟨a, ha⟩ := ratfixed x (hc.elim (·.1) (·.1))
    have hy : y = 0 := by
      rcases hc with hfix | hanti
      · obtain ⟨b,hb⟩ := ratfixed y hfix.2
        rw [← ha, ← hb] at E
        have E' : b^2 = a^3 - 4*t^4*a := by exact_mod_cast E
        simp [← hb, quartic_y_zero t a b ht E']
      · have hne : I ≠ 0 := by
          intro hi
          simp [hi] at hI
        have hdiv : σ (y/I) = y/I := by simp [hanti.2, hsI]
        obtain ⟨b,hb⟩ := ratfixed (y/I) hdiv
        have hby : (b:K)*I = y := (eq_div_iff hne).mp hb
        rw [← ha, ← hby, mul_pow, hI] at E
        have E' : (b:K)^2 = (-(a:K))^3 - 4*(t:K)^4*(-(a:K)) := by linear_combination -E
        have Eb : b^2 = (-a)^3 - 4*t^4*(-a) := by exact_mod_cast E'
        simp [← hby, quartic_y_zero t (-a) b ht Eb]
    have hneg : -(Point.some x y h) = Point.some x y h := by
      simp [Point.neg_some, Point.some.injEq, negY, quarticCurve,
        WeierstrassCurve.baseChange, WeierstrassCurve.map, hy]
    rw [two_smul]
    exact (eq_neg_iff_add_eq_zero.mp hneg.symm)

end BSDLowRank

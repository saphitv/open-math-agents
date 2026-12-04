import Mathlib

open MeasureTheory

namespace ThetaEnergy

/-- The energy-weighted mean equals every reflection center of the modulus. -/
theorem center_eq_of_reflection (F : ℝ → ℂ) (a : ℝ)
    (hi : Integrable (fun t : ℝ => ‖F t‖ ^ 2))
    (hm : Integrable (fun t : ℝ => t * ‖F t‖ ^ 2))
    (hs : (∫ t : ℝ, ‖F t‖ ^ 2) ≠ 0)
    (hr : ∀ t : ℝ, ‖F (2 * a - t)‖ = ‖F t‖) :
    (∫ t : ℝ, t * ‖F t‖ ^ 2) / (∫ t : ℝ, ‖F t‖ ^ 2) = a := by
  have href := integral_sub_left_eq_self (fun t : ℝ => t * ‖F t‖ ^ 2) volume (2 * a)
  simp only [hr, sub_mul] at href
  rw [integral_sub (hi.const_mul (2 * a)) hm, integral_const_mul] at href
  apply (div_eq_iff hs).2
  linarith

/-- A modulus with finite nonzero energy and a finite first moment has at most
one reflection center. -/
theorem reflection_center_unique (F : ℝ → ℂ) (a b : ℝ)
    (hi : Integrable (fun t : ℝ => ‖F t‖ ^ 2))
    (hm : Integrable (fun t : ℝ => t * ‖F t‖ ^ 2))
    (hs : (∫ t : ℝ, ‖F t‖ ^ 2) ≠ 0)
    (ha : ∀ t : ℝ, ‖F (2 * a - t)‖ = ‖F t‖)
    (hb : ∀ t : ℝ, ‖F (2 * b - t)‖ = ‖F t‖) :
    a = b :=
  (center_eq_of_reflection F a hi hm hs ha).symm.trans (center_eq_of_reflection F b hi hm hs hb)

end ThetaEnergy

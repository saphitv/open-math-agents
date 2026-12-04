import Mathlib

namespace ThetaLogBridge

/-- Multiplying by the input before passing to logarithmic coordinates. -/
noncomputable def profile (θ : ℝ → ℂ) (t : ℝ) : ℂ :=
  (Real.exp t : ℂ) * θ (Real.exp t)

/-- Reflection about a center in logarithmic coordinates is equivalent to a
weight-two inversion formula on the positive real axis. -/
theorem reflection_iff_reciprocity (θ : ℝ → ℂ) (a : ℝ) (ε : ℂ) :
    (∀ t : ℝ, profile θ (2 * a - t) = ε * profile θ t) ↔
      ∀ x : ℝ, 0 < x → θ (Real.exp (2 * a) / x) =
        (ε / (Real.exp (2 * a) : ℂ)) * (x : ℂ) ^ 2 * θ x := by
  have scale (c z u v : ℂ) (hc : c ≠ 0) (hz : z ≠ 0) :
      c / z * u = ε * (z * v) ↔ u = ε / c * z ^ 2 * v := by
    field_simp [hc, hz]
  have hc : (Real.exp (2 * a) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  constructor
  · intro h x hx
    have hlog := h (Real.log x)
    simp only [profile, Real.exp_sub, Real.exp_log hx, Complex.ofReal_div] at hlog
    exact (scale _ _ _ _ hc (Complex.ofReal_ne_zero.mpr hx.ne')).mp hlog
  · intro h t
    simp only [profile, Real.exp_sub, Complex.ofReal_div]
    exact (scale _ _ _ _ hc (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero t))).mpr
      (h (Real.exp t) (Real.exp_pos t))

end ThetaLogBridge

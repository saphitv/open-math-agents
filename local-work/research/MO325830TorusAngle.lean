import Mathlib

namespace GramRoot

theorem fourth_torus_trace :
    let w := Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)
    w ≠ 0 ∧ w + w⁻¹ = 1 := by
  dsimp only
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  have h : Complex.cos (((Real.pi / 3 : ℝ) : ℂ)) = 1 / 2 := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_three]
    norm_num
  rw [Complex.cos, neg_mul, Complex.exp_neg] at h
  linear_combination 2 * h

end GramRoot

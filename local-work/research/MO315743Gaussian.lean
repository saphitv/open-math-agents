import Mathlib

namespace OMA.S_mo_315743

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

private theorem normal_sq_moment :
    ∫ x : ℝ, Real.exp (x^2/4) ∂gaussianReal 0 1 = Real.sqrt 2 := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have h (x : ℝ) : gaussianPDFReal 0 1 x • Real.exp (x^2/4) =
      Real.sqrt 2 * gaussianPDFReal 0 2 x := by
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, NNReal.coe_ofNat,
      sub_zero, mul_one]
    rw [mul_assoc, ← Real.exp_add]
    have he : -(x^2) / 2 + x^2 / 4 = -(x^2) / (2*2) := by ring
    rw [he, ← mul_assoc, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    have hp : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    field_simp
  simp_rw [h]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ (by norm_num), mul_one]

private theorem gaussian_sq_moment (d : ℕ) :
    ∫ x : Space d, Real.exp (‖x‖^2/4) ∂stdGaussian (Space d) = (Real.sqrt 2)^d := by
  rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by fun_prop)]
  have h (y : Fin d → ℝ) : Real.exp (‖WithLp.toLp 2 y‖^2/4) =
      ∏ i, Real.exp ((y i)^2/4) := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_div, Real.exp_sum]
  simp_rw [h]
  rw [integral_fintype_prod_eq_prod (fun (_ : Fin d) (x : ℝ) => Real.exp (x^2/4))]
  simp [normal_sq_moment]

theorem gaussian_radius_tail (d : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (stdGaussian (Space d)).real {x | R < ‖x‖} ≤
      (Real.sqrt 2)^d * Real.exp (-(R^2)/4) := by
  let μ := stdGaussian (Space d)
  have hm := gaussian_sq_moment d
  have hi : Integrable (fun x : Space d => Real.exp (‖x‖^2/4)) μ := by
    by_contra hi
    rw [integral_undef hi] at hm
    exact (ne_of_gt (by positivity : 0 < (Real.sqrt 2)^d)) hm.symm
  have hsub : {x : Space d | R < ‖x‖} ⊆ {x | Real.exp (R^2/4) ≤ Real.exp (‖x‖^2/4)} := by
    intro x hx
    exact Real.exp_le_exp.mpr (by have hz : R < ‖x‖ := hx; nlinarith [sq_nonneg (‖x‖-R)])
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ (fun x : Space d => (Real.exp_pos (‖x‖^2/4)).le)) hi (Real.exp (R^2/4))
  change _ ≤ (∫ x : Space d, Real.exp (‖x‖^2/4) ∂stdGaussian (Space d)) at hmark
  rw [hm] at hmark
  have hb := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hsub) (Real.exp_pos _).le).trans hmark
  rw [show -(R^2)/4 = -(R^2/4) by ring, Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr ((mul_comm _ _).trans_le hb)

end OMA.S_mo_315743

#print axioms OMA.S_mo_315743.gaussian_radius_tail

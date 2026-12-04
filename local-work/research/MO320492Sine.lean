import Mathlib

open MeasureTheory ProbabilityTheory
namespace OMA.S_mo_320492

private theorem gaussian_cos_nonneg (u : ℝ) :
    0 ≤ ∫ x : ℝ, Real.cos (u*x) ∂gaussianReal 0 1 := by
  let μ := gaussianReal 0 1
  have he : Integrable (fun x : ℝ => Complex.exp ((u*x : ℝ) * Complex.I)) μ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards with x
    exact (Complex.norm_exp_ofReal_mul_I (u*x)).le
  have h := integral_re he
  simp only [RCLike.re_eq_complex_re, Complex.exp_ofReal_mul_I_re] at h
  have hc : (∫ x : ℝ, Complex.exp ((u*x : ℝ) * Complex.I) ∂μ) =
      ((Real.exp (-(u^2)/2) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul]
    rw [← charFun_apply_real, charFun_gaussianReal]
    push_cast
    simp [neg_div]
  rw [h, hc]
  exact (Real.exp_pos _).le

theorem sine_obstruction (K : ℝ) : ∃ w : ℝ,
    K * (∫ x, (Real.sin (w*x))^2 ∂gaussianReal 0 1) <
      ∫ x, (deriv (fun y : ℝ => Real.sin (w*y)) x)^2 ∂gaussianReal 0 1 := by
  let μ := gaussianReal 0 1
  let w := |K| + 2
  refine ⟨w, ?_⟩
  have hcos_int : Integrable (fun x : ℝ => (Real.cos (w*x))^2) μ := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.cos (w*x)))]
    nlinarith [Real.sin_sq_add_cos_sq (w*x), sq_nonneg (Real.sin (w*x))]
  have hsin_nonneg : 0 ≤ ∫ x : ℝ, (Real.sin (w*x))^2 ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  have hsin : (∫ x : ℝ, (Real.sin (w*x))^2 ∂μ) ≤ 1 := by
    calc
      _ ≤ ∫ _ : ℝ, (1:ℝ) ∂μ := by
        apply integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _)) (integrable_const 1)
        filter_upwards with x
        nlinarith [Real.sin_sq_add_cos_sq (w*x), sq_nonneg (Real.cos (w*x))]
      _ = _ := by simp [μ]
  have hdouble : (∫ x : ℝ, Real.cos ((2*w)*x) ∂μ) =
      2 * (∫ x : ℝ, (Real.cos (w*x))^2 ∂μ) - 1 := by
    simp_rw [mul_assoc 2 w, Real.cos_two_mul]
    rw [integral_sub (hcos_int.const_mul 2) (integrable_const 1), integral_const_mul]
    simp [μ]
  have hc := gaussian_cos_nonneg (2*w)
  change 0 ≤ ∫ x : ℝ, Real.cos ((2*w)*x) ∂μ at hc
  rw [hdouble] at hc
  have hder (x : ℝ) : deriv (fun y : ℝ => Real.sin (w*y)) x = w * Real.cos (w*x) := by
    simpa [mul_comm] using (((hasDerivAt_id x).const_mul w).sin).deriv
  change K * _ < ∫ x : ℝ, (deriv _ x)^2 ∂μ
  simp_rw [hder, mul_pow]
  rw [integral_const_mul]
  calc
    _ ≤ |K| * (∫ x : ℝ, (Real.sin (w*x))^2 ∂μ) :=
      mul_le_mul_of_nonneg_right (le_abs_self K) hsin_nonneg
    _ ≤ |K| * 1 := mul_le_mul_of_nonneg_left hsin (abs_nonneg K)
    _ < w^2 * (1/2) := by dsimp [w]; nlinarith [sq_nonneg |K|, abs_nonneg K]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg w)

end OMA.S_mo_320492
#print axioms OMA.S_mo_320492.sine_obstruction

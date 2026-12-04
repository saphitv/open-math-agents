import Mathlib

open MeasureTheory

theorem theta_reflection_of_correlation_sq (F : ℝ → ℂ) (a : ℝ) (hf : Continuous F)
    (hi : Integrable (fun t : ℝ => ‖F t‖ ^ 2))
    (h : (∫ t : ℝ, inner ℝ (F t) (F (2 * a - t))) ^ 2 = (∫ t : ℝ, ‖F t‖ ^ 2) ^ 2) :
    (∀ t, F (2 * a - t) = F t) ∨ (∀ t, F (2 * a - t) = -F t) := by
  let R : ℝ → ℂ := fun t => F (2 * a - t)
  have hR : Continuous R := hf.comp (continuous_const.sub continuous_id)
  have hiR : Integrable (fun t => ‖R t‖ ^ 2) := hi.comp_sub_left (2 * a)
  have hRint : (∫ t, ‖R t‖ ^ 2) = ∫ t, ‖F t‖ ^ 2 :=
    integral_sub_left_eq_self (fun t => ‖F t‖ ^ 2) volume (2 * a)
  have rigid (G : ℝ → ℂ) (hG : Continuous G) (hiG : Integrable (fun t => ‖G t‖ ^ 2))
      (hGint : (∫ t, ‖G t‖ ^ 2) = ∫ t, ‖F t‖ ^ 2)
      (hc : (∫ t, inner ℝ (F t) (G t)) = ∫ t, ‖F t‖ ^ 2) (t : ℝ) : G t = F t := by
    have hcross : Integrable (fun x => inner ℝ (F x) (G x)) := by
      apply (hi.add hiG).mono' (hf.inner hG).aestronglyMeasurable
      filter_upwards [] with x
      change |inner ℝ (F x) (G x)| ≤ ‖F x‖ ^ 2 + ‖G x‖ ^ 2
      apply (abs_real_inner_le_norm _ _).trans
      nlinarith [sq_nonneg (‖F x‖ - ‖G x‖), sq_nonneg ‖F x‖, sq_nonneg ‖G x‖]
    have hdiff : Integrable (fun x => ‖F x - G x‖ ^ 2) := by
      simp_rw [norm_sub_sq_real]
      exact (hi.sub (hcross.const_mul 2)).add hiG
    have hzero : (∫ x, ‖F x - G x‖ ^ 2) = 0 := by
      simp_rw [norm_sub_sq_real]
      rw [integral_add (hi.sub' (hcross.const_mul 2)) hiG,
        integral_sub hi (hcross.const_mul 2), integral_const_mul, hc, hGint]
      ring
    have hae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hdiff).mp hzero
    have heq := Measure.eq_of_ae_eq hae ((hf.sub hG).norm.pow 2) continuous_zero
    have ht : ‖F t - G t‖ ^ 2 = 0 := congrFun heq t
    exact (sub_eq_zero.mp (norm_eq_zero.mp ((sq_eq_zero_iff).mp ht))).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with hpos | hneg
  · exact Or.inl (rigid R hR hiR hRint hpos)
  · right
    have hiN : Integrable (fun t => ‖-R t‖ ^ 2) := by simpa only [norm_neg] using hiR
    have hNint : (∫ t, ‖-R t‖ ^ 2) = ∫ t, ‖F t‖ ^ 2 := by simpa only [norm_neg] using hRint
    have hcN : (∫ t, inner ℝ (F t) (-R t)) = ∫ t, ‖F t‖ ^ 2 := by
      simp_rw [inner_neg_right, integral_neg]
      change -(∫ t, inner ℝ (F t) (F (2 * a - t))) = ∫ t, ‖F t‖ ^ 2
      rw [hneg, neg_neg]
    intro t
    exact neg_eq_iff_eq_neg.mp (rigid (fun x => -R x) hR.neg hiN hNint hcN t)

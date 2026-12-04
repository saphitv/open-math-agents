import Mathlib

/-! An unrestricted rational integrand for which the double contour integral is
not rational in its parameter on any neighborhood of zero. -/

namespace MeirGeneral
open Complex Real Metric Polynomial
noncomputable section
private abbrev radius : ℝ := 99 / 100
private abbrev tau : ℂ := 2 * (Real.pi : ℂ) * I

def exampleIntegral (x : ℂ) : ℂ :=
  ∮ b in C(0,radius), ∮ a in C(0,radius), b⁻¹ * ((a^2-a+x)⁻¹)

theorem example_pole_free {a b x : ℂ} (ha : ‖a‖ = radius) (hb : ‖b‖ = radius)
    (hx : ‖x‖ < 1/1000) : b ≠ 0 ∧ a^2-a+x ≠ 0 := by
  constructor
  · intro h
    norm_num [h,radius] at hb
  · intro h
    have he : a*(a-1) = -x := by linear_combination h
    have hr : 1 ≤ ‖a‖+‖a-1‖ := by
      simpa only [sub_sub_cancel, norm_one] using norm_sub_le a (a-1)
    have hn := congrArg norm he
    rw [norm_mul, norm_neg, ha] at hn
    rw [ha] at hr
    dsimp [radius] at hr hn
    linarith

theorem example_value {t : ℂ} (ht : ‖t‖ < 1/100) :
    exampleIntegral (t*(1-t)) = tau^2 / (2*t-1) := by
  have hnorm : 1 ≤ ‖1-t‖+‖t‖ := by simpa using norm_add_le (1-t) t
  have hfar : radius < ‖1-t‖ := by dsimp [radius]; linarith
  have hf : DifferentiableOn ℂ (fun a : ℂ => (a-(1-t))⁻¹) (closedBall 0 radius) := by
    intro z hz
    have hn : ‖z‖ ≤ radius := by simpa using hz
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.inv
    · fun_prop
    · exact sub_ne_zero.mpr (fun he => (ne_of_lt (hn.trans_lt hfar)) (congrArg norm he))
  have hi := hf.circleIntegral_sub_inv_smul (w := t) (by simpa [radius] using
    (show ‖t‖ < 99/100 by linarith))
  have hin : (∮ z in C(0,radius), (z^2-z+t*(1-t))⁻¹) = tau/(2*t-1) := by
    simpa only [show ∀ z : ℂ, z^2-z+t*(1-t) = (z-t)*(z-(1-t)) by intro z; ring,
      show t-(1-t) = 2*t-1 by ring, mul_inv_rev, smul_eq_mul, div_eq_mul_inv, mul_comm] using hi
  have hout := circleIntegral.integral_sub_center_inv (0 : ℂ) (by norm_num [radius] : radius ≠ 0)
  unfold exampleIntegral
  simp_rw [circleIntegral.integral_const_mul, hin]
  simp only [sub_zero] at hout
  rw [show (fun b : ℂ => b⁻¹*(tau/(2*t-1))) = (fun b => (tau/(2*t-1))*b⁻¹) by funext; ring,
    circleIntegral.integral_const_mul, hout]
  ring

/-- A polynomial identity in the parameter t would give incompatible values at 0 and 1. -/
theorem no_rational_germ (δ : ℝ) (hδ : 0 < δ) :
    ¬ ∃ P Q : Polynomial ℂ, ∀ x : ℂ, ‖x‖ < δ →
      Q.eval x ≠ 0 ∧ exampleIntegral x = P.eval x / Q.eval x := by
  rintro ⟨P,Q,h⟩
  let s : Polynomial ℂ := X*(1-X)
  let ε : ℝ := min (1/100) (δ/3)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hp : (2*X-1)*P.comp s = C (tau^2)*Q.comp s := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (infinite_of_mem_nhds (0 : ℂ) (ball_mem_nhds _ hε)).mono
    intro t ht
    have hlt : ‖t‖ < ε := by simpa using ht
    have ht1 := hlt.trans_le (min_le_left (1/100 : ℝ) (δ/3))
    have ht2 := hlt.trans_le (min_le_right (1/100 : ℝ) (δ/3))
    have hu : ‖1-t‖ ≤ 2 := by have := norm_sub_le (1 : ℂ) t; rw [norm_one] at this; linarith
    have hpar : ‖t*(1-t)‖ < δ := by rw [norm_mul]; nlinarith [mul_le_mul_of_nonneg_left hu (norm_nonneg t)]
    have ⟨hq, he⟩ := h _ hpar
    rw [example_value ht1] at he
    have hden : 2*t-1 ≠ 0 := by
      intro eq
      have heq : t = 1/2 := by linear_combination eq/2
      norm_num [heq] at ht1
    simp only [Set.mem_ofPred_eq, eval_mul, eval_sub, eval_ofNat, eval_X, eval_one, eval_comp, s, eval_C]
    linear_combination -(div_eq_div_iff hden hq).mp he
  have ha := congrArg (Polynomial.eval (0 : ℂ)) hp
  have hb := congrArg (Polynomial.eval (1 : ℂ)) hp
  simp [s] at ha hb
  obtain ⟨hn, _⟩ := h 0 (by simpa using hδ)
  have ht : tau ≠ 0 := Complex.two_pi_I_ne_zero
  exact (mul_ne_zero (pow_ne_zero 2 ht) hn) (by linear_combination -(ha + hb)/2)

end
end MeirGeneral
#print axioms MeirGeneral.example_pole_free
#print axioms MeirGeneral.no_rational_germ

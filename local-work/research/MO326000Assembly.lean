import OMAStatements.S_mo_326000

namespace OMA.S_mo_326000
open Polynomial MeasureTheory

private noncomputable def window (a b : ℝ) : ℝ[X] := (X - C a)^2 * (X-C b)^2

private lemma window_eval (a b x : ℝ) : (window a b).eval x = (x-a)^2*(x-b)^2 := by
  simp [window]

private lemma window_ends (a b : ℝ) :
    (window a b).eval a = 0 ∧ (window a b).eval b = 0 ∧
    (window a b).derivative.eval a = 0 ∧ (window a b).derivative.eval b = 0 := by
  simp [window, derivative_mul, derivative_pow]

private lemma window_mass (a b : ℝ) (hab : a < b) : 0 < ∫ x in a..b, (window a b).eval x := by
  apply intervalIntegral.integral_pos hab (window a b).continuousOn
  · intro x _
    rw [window_eval]
    positivity
  · refine ⟨(a+b)/2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [window_eval]
    exact mul_pos (sq_pos_of_ne_zero (by linarith)) (sq_pos_of_ne_zero (by linarith))

private lemma uniform_from_energy (a b : ℝ) (hab : a < b) (Q : ℝ[X]) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℝ[X]) (l : ℝ), 1 ≤ l →
      (∀ x : ℝ, 1 ≤ (p.eval x)^2 + (1-x^2)*(p.derivative.eval x)^2/l) →
      (∫ x in a..b, (window a b).eval x * ((p.eval x)^2 + (1-x^2)*(p.derivative.eval x)^2/l)) =
        (∫ x in a..b, (2*(window a b).eval x + Q.eval x/(2*l))*(p.eval x)^2) →
      c ≤ ∫ x in a..b, |p.eval x|^2 := by
  let w := window a b
  let f (x : ℝ) := 2*w.eval x + |Q.eval x|
  have hf : Continuous f := (continuous_const.mul w.continuous).add Q.continuous.abs
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab.le) hf.continuousOn
  let M := max 1 (f z)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨(∫ x in a..b, w.eval x) / M, div_pos (window_mass a b hab) hM, ?_⟩
  intro p l hl he hi
  apply (div_le_iff₀ hM).2
  rw [mul_comm, ← intervalIntegral.integral_const_mul]
  have hc₁ : Continuous (fun x : ℝ => w.eval x * ((p.eval x)^2 + (1-x^2)*(p.derivative.eval x)^2/l)) := by
    fun_prop
  have hc₂ : Continuous (fun x : ℝ => (2*w.eval x + Q.eval x/(2*l))*(p.eval x)^2) := by fun_prop
  have hc₃ : Continuous (fun x : ℝ => M * |p.eval x|^2) := by fun_prop
  calc
    (∫ x in a..b, w.eval x) ≤ _ :=
      intervalIntegral.integral_mono_on hab.le (w.continuous.intervalIntegrable ..)
        (hc₁.intervalIntegrable ..) fun x _ => by
          have hw : 0 ≤ w.eval x := by dsimp [w]; rw [window_eval]; positivity
          simpa using mul_le_mul_of_nonneg_left (he x) hw
    _ = _ := hi
    _ ≤ _ := intervalIntegral.integral_mono_on hab.le (hc₂.intervalIntegrable ..)
      (hc₃.intervalIntegrable ..) fun x hx => by
        rw [sq_abs]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have hq : Q.eval x / (2*l) ≤ |Q.eval x| := by
          apply (div_le_iff₀ (by linarith)).2
          exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith))
        exact (add_le_add_right hq _).trans ((hmax hx).trans (le_max_right _ _))

private lemma phi_value_zero (σ : ℝ) (k : ℕ) : (phi σ k).eval 0 = 1 := by
  classical
  simp [phi, eval_finsetSum, eval_monomial, amplitude, zero_pow_eq]

private lemma phi_degree_zero (σ : ℝ) : phi σ 0 = 1 := by
  simp [phi, amplitude]

end OMA.S_mo_326000

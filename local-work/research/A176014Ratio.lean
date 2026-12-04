import Mathlib

open Filter
open scoped Topology

namespace CollatzLevels

/-- The level ratio converges to the positive fixed point precisely when the forcing
fraction approaches one third. A finite prefix can be discarded in both hypotheses. -/
theorem ratio_tendsto_iff_fraction (r q : ℕ → ℝ)
    (hr : ∀ᶠ n in atTop, 1 ≤ r n)
    (hrec : ∀ᶠ n in atTop, r (n + 1) = 1 + q n / r n) :
    Tendsto r atTop (𝓝 ((3 + Real.sqrt 21) / 6)) ↔
      Tendsto q atTop (𝓝 (1 / 3)) := by
  let L : ℝ := (3 + Real.sqrt 21) / 6
  change Tendsto r atTop (𝓝 L) ↔ Tendsto q atTop (𝓝 (1 / 3))
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)
  have hs0 := Real.sqrt_nonneg (21 : ℝ)
  have hL : 1 ≤ L := by dsimp [L]; nlinarith
  have hL' : L ≤ 3 / 2 := by dsimp [L]; nlinarith
  have hfix : (L - 1) * L = 1 / 3 := by dsimp [L]; nlinarith
  constructor
  · intro h
    have hsucc : Tendsto (fun n => r (n + 1)) atTop (𝓝 L) :=
      h.comp (tendsto_add_atTop_nat 1)
    rw [← hfix]
    apply ((hsucc.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul h).congr'
    filter_upwards [hr, hrec] with n hn he
    rw [he]
    field_simp [show r n ≠ 0 by linarith]
    ring
  · intro h
    have herr : ∀ᶠ n in atTop, |r (n + 1) - L| ≤
        |q n - 1 / 3| + |r n - L| / 2 := by
      filter_upwards [hr, hrec] with n hn he
      have hpos : 0 < r n := by linarith
      have hid : r (n + 1) - L =
          ((q n - 1 / 3) - (L - 1) * (r n - L)) / r n := by
        rw [he, eq_div_iff hpos.ne']
        field_simp [hpos.ne']
        nlinarith [hfix]
      rw [hid, abs_div, abs_of_pos hpos]
      calc
        _ ≤ |(q n - 1 / 3) - (L - 1) * (r n - L)| :=
          div_le_self (abs_nonneg _) hn
        _ ≤ |q n - 1 / 3| + |(L - 1) * (r n - L)| := abs_sub _ _
        _ ≤ _ := by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hL)]
          nlinarith [mul_nonneg (sub_nonneg.mpr hL') (abs_nonneg (r n - L))]
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have hsmall : ∀ᶠ n in atTop, |q n - 1 / 3| < ε / 4 := by
      simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp h (ε / 4) (by positivity))
    obtain ⟨N, hN⟩ := eventually_atTop.1 (herr.and hsmall)
    have hbound (k : ℕ) : |r (N + k) - L| ≤
        (1 / 2 : ℝ) ^ k * |r N - L| + ε / 2 := by
      induction k with
      | zero => simp; linarith
      | succ k ih =>
        obtain ⟨h1, h2⟩ := hN (N + k) (by omega)
        rw [pow_succ, Nat.add_succ]
        linarith
    have hdec : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k * |r N - L|) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const |r N - L|
    obtain ⟨K, hK⟩ := eventually_atTop.1 (hdec.eventually_lt_const (show 0 < ε / 2 by positivity))
    refine ⟨N + K, fun n hn => ?_⟩
    have h1 := hbound (n - N)
    have h2 := hK (n - N) (by omega)
    rw [show N + (n - N) = n by omega] at h1
    rw [Real.dist_eq]
    linarith

end CollatzLevels

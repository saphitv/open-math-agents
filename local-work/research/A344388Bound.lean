import OMAStatements.S_oeis_a344388

namespace OMA.S_oeis_a344388

open Filter
open scoped Topology

private theorem b_pos_from_four (k : ℕ) : 0 < b (4 + k) := by
  induction k using Nat.stepInduction 3 with
  | base k hk => interval_cases k <;> decide
  | step n ih =>
    have h : 0 < b (4+n+1) := by simpa [Nat.add_assoc] using ih 1 (by decide)
    change 0 < b (4+n+2) * b (4+n) + b (4+n+1)
    omega

/-- Three lower bounds on normalized logs propagate to every later index. -/
theorem log_growth_lower (ρ L : ℝ) (hρ : ρ ^ 3 = ρ ^ 2 + 1)
    (N : ℕ) (hN : 4 ≤ N)
    (hstart : ∀ i : ℕ, i < 3 → L * ρ ^ (N+i) ≤ Real.log (b (N+i) : ℝ)) :
    ∀ k : ℕ, L * ρ ^ (N+k) ≤ Real.log (b (N+k) : ℝ) := by
  intro k
  induction k using Nat.stepInduction 3 with
  | base k hk => exact hstart k hk
  | step n ih =>
    let m := N + n
    have hpos (s : ℕ) (hs : 4 ≤ s) : (0 : ℝ) < b s := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
      exact_mod_cast b_pos_from_four k
    have hm := hpos m (by dsimp [m]; omega)
    have hm₂ := hpos (m+2) (by dsimp [m]; omega)
    have hprod : (b (m+2) : ℝ) * b m ≤ b (m+3) := by
      rw [b]
      push_cast
      exact le_add_of_nonneg_right (by positivity)
    have hlog := Real.log_le_log (mul_pos hm₂ hm) hprod
    rw [Real.log_mul hm₂.ne' hm.ne'] at hlog
    have hrec : ρ ^ (m+3) = ρ ^ (m+2) + ρ ^ m := by
      rw [pow_add, hρ, pow_add]
      ring
    change L * ρ^(m+3) ≤ Real.log (b (m+3) : ℝ)
    rw [hrec, mul_add]
    exact (add_le_add (ih 2 (by decide)) (ih 0 (by decide))).trans hlog

private theorem binary_certificate (n e d a : ℕ) (hd : 0 < d)
    (hb : 2^e * d ≤ b n) (ha : 2^a ≤ d^2048) :
    ((e : ℝ) + a / 2048) * 0.6931471803 ≤ Real.log (b n : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h₁ : (2 : ℝ)^e * d ≤ b n := by exact_mod_cast hb
  have h₂ : (2 : ℝ)^a ≤ (d : ℝ)^2048 := by exact_mod_cast ha
  have h₃ := Real.log_le_log (by positivity) h₁
  have h₄ := Real.log_le_log (by positivity) h₂
  rw [Real.log_mul (by positivity) hd'.ne', Real.log_pow] at h₃
  rw [Real.log_pow, Real.log_pow] at h₄
  calc
    _ ≤ ((e : ℝ) + a / 2048) * Real.log 2 :=
      mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by positivity)
    _ ≤ _ := by push_cast at h₄; linarith only [h₃, h₄]

private theorem upper_rho (ρ : ℝ) (hr : 1 < ρ) (hc : ρ^3 = ρ^2+1) :
    ρ ≤ 1.465571232 := by
  by_contra! h
  have h₁ : (1.465571232 : ℝ)^2 ≤ ρ^2 := by gcongr
  have h₂ : 1.465571232^2 * (1.465571232-1) < ρ^2 * (ρ-1) :=
    calc
      _ < 1.465571232^2 * (ρ-1) := mul_lt_mul_of_pos_left (by linarith) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (by linarith)
  nlinarith

set_option exponentiation.threshold 50000 in
set_option maxRecDepth 60000 in
set_option maxHeartbeats 600000 in
theorem certified_log_tail (ρ : ℝ) (hr : 1 < ρ) (hc : ρ^3 = ρ^2+1) (k : ℕ) :
    0.05588263 * ρ^(28+k) ≤ Real.log (b (28+k) : ℝ) := by
  apply log_growth_lower ρ _ hc 28 (by decide) _ k
  intro i hi
  have hu := upper_rho ρ hr hc
  have hr₀ : 0 ≤ ρ := by linarith
  calc
    _ ≤ 0.05588263 * (1.465571232 : ℝ)^(28+i) := by gcongr
    _ ≤ _ := by
      interval_cases i
      · exact le_trans (by norm_num)
          (binary_certificate 28 3570 80384 33371 (by decide) (by decide) (by decide))
      · exact le_trans (by norm_num)
          (binary_certificate 29 5239 127933 34744 (by decide) (by decide) (by decide))
      · exact le_trans (by norm_num)
          (binary_certificate 30 7686 130529 34803 (by decide) (by decide) (by decide))

private theorem strict_exp_bound : 1.05747356 < Real.exp 0.05588263 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.05588263) 6
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at h
  linarith

theorem certified_growth_tail (ρ : ℝ) (hr : 1 < ρ) (hc : ρ^3 = ρ^2+1) (n : ℕ)
    (hn : 28 ≤ n) : 1.05747356 < Real.exp (Real.log (b n : ℝ) / ρ^n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hpos : 0 < ρ := by linarith
  exact strict_exp_bound.trans_le (Real.exp_le_exp.mpr
    ((le_div_iff₀ (pow_pos hpos _)).mpr (certified_log_tail ρ hr hc k)))

theorem certified_lower_of_limit (ρ L : ℝ) (hr : 1 < ρ) (hc : ρ^3 = ρ^2+1)
    (hL : Tendsto (fun n : ℕ => Real.log (b n : ℝ) / ρ^n) atTop (𝓝 L)) :
    1.05747356 < Real.exp L := by
  have hr₀ : 0 < ρ := by linarith
  have lower : 0.05588263 ≤ L := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hL
    filter_upwards [eventually_ge_atTop 28] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact (le_div_iff₀ (pow_pos hr₀ _)).mpr (certified_log_tail ρ hr hc k)
  exact strict_exp_bound.trans_le (Real.exp_le_exp.mpr lower)

#print axioms certified_growth_tail
#print axioms certified_lower_of_limit
end OMA.S_oeis_a344388

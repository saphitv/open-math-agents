import Mathlib

namespace Beraha

open Real Set Filter
open scoped Topology

noncomputable def charge (m : ℕ) : ℝ := 1 - 6 / ((m : ℝ) * (m + 1))
noncomputable def number (m : ℕ) : ℝ := 4 * Real.cos (Real.pi / m) ^ 2

lemma log_cos_le {x : ℝ} (hx : 0 ≤ x) (hxpi : x < π / 2) :
    log (cos x) ≤ -(x ^ 2) / 2 := by
  let f := fun t : ℝ => log (cos t) + t ^ 2 / 2
  have hder (t : ℝ) (ht : t ∈ Icc 0 x) : HasDerivAt f (t - tan t) t := by
    have hcos : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, ht.1], ht.2.trans_lt hxpi⟩
    have hlog := (hasDerivAt_log hcos.ne').comp t (hasDerivAt_cos t)
    have hquad := ((hasDerivAt_id t).pow 2).div_const (2 : ℝ)
    convert hlog.add hquad using 1 <;> try rfl
    simp [tan_eq_sin_div_cos, div_eq_mul_inv]
    ring
  have anti : AntitoneOn f (Icc 0 x) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' := interior_subset ht
        rw [(hder t ht').deriv]
        exact sub_nonpos.mpr (le_tan ht'.1 (ht'.2.trans_lt hxpi)))
  have h := anti ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  simp [f] at h
  linarith

lemma large (m : ℕ) (hm : 6 ≤ m) : number (m + 1) ≤ (4 : ℝ) ^ charge m := by
  let t : ℝ := m
  let x : ℝ := π / (t + 1)
  have ht : 6 ≤ t := by dsimp [t]; exact_mod_cast hm
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t + 1 := by linarith
  have hx : 0 ≤ x := div_nonneg pi_pos.le ht1.le
  have hxpi : x < π / 2 := by
    dsimp [x]
    apply (div_lt_iff₀ ht1).2
    nlinarith [pi_pos, mul_nonneg (show 0 ≤ t - 6 by linarith) pi_pos.le]
  have hcos : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hxpi⟩
  have hlog := log_cos_le hx hxpi
  have hcosSq : cos x ^ 2 ≤ exp (-(x ^ 2)) := by
    rw [← exp_log hcos, ← exp_nat_mul]
    exact exp_le_exp.mpr (by norm_num; linarith)
  have hfour : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
    ring
  have hconst : 6 * log 4 ≤ (6 / 7) * π ^ 2 := by
    rw [hfour]
    nlinarith [pi_gt_d2, log_two_lt_d9, sq_nonneg (π - 3.14)]
  have hratio : (6 : ℝ) / 7 ≤ t / (t + 1) := (le_div_iff₀ ht1).2 (by linarith)
  have hprod : 6 * log 4 * (t + 1) ≤ t * π ^ 2 := by
    apply (le_div_iff₀ ht1).1
    convert hconst.trans (mul_le_mul_of_nonneg_right hratio (sq_nonneg π)) using 1
    ring
  have hgap : (6 * log 4) / (t * (t + 1)) ≤ x ^ 2 := by
    calc
      _ = (6 * log 4 * (t + 1)) / (t * (t + 1) ^ 2) := by
        field_simp
      _ ≤ (t * π ^ 2) / (t * (t + 1) ^ 2) :=
        div_le_div_of_nonneg_right hprod (by positivity)
      _ = x ^ 2 := by
        dsimp [x]
        field_simp
  have hterm : log 4 - x ^ 2 ≤ log 4 * charge m := by
    change log 4 - x ^ 2 ≤ log 4 * (1 - 6 / (t * (t + 1)))
    rw [mul_sub, mul_one, ← mul_div_assoc, mul_comm (log 4) 6]
    linarith
  calc
    number (m + 1) = 4 * cos x ^ 2 := by simp [number, x, t]
    _ ≤ 4 * exp (-(x ^ 2)) := mul_le_mul_of_nonneg_left hcosSq (by norm_num)
    _ = exp (log 4 - x ^ 2) := by rw [sub_eq_add_neg, exp_add, exp_log (by norm_num)]
    _ ≤ exp (log 4 * charge m) := exp_le_exp.mpr hterm
    _ = (4 : ℝ) ^ charge m := (rpow_def_of_pos (by norm_num) _).symm

lemma small2 : number 3 = (4 : ℝ) ^ charge 2 := by
  norm_num [number, charge, cos_pi_div_three]

lemma small3 : number 4 = (4 : ℝ) ^ charge 3 := by
  norm_num [number, charge, cos_pi_div_four, div_pow, Real.sq_sqrt, ← Real.sqrt_eq_rpow]

lemma small4 : number 5 < (4 : ℝ) ^ charge 4 := by
  have hs : (√5 : ℝ) ≤ 56 / 25 := Real.sqrt_le_iff.2 (by norm_num)
  have hb : number 5 ≤ 131 / 50 := by
    simp only [number, Nat.cast_ofNat, cos_pi_div_five]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]
  have h : ((4 : ℝ) ^ charge 4) ^ (10 : ℕ) = (4 : ℝ) ^ (7 : ℕ) := by
    rw [← rpow_mul_natCast (x := (4 : ℝ)) (by norm_num)]
    change (4 : ℝ) ^ (charge 4 * 10) = _
    rw [show charge 4 * (10 : ℝ) = ((7 : ℕ) : ℝ) by norm_num [charge], rpow_natCast]
  apply hb.trans_lt
  apply lt_of_pow_lt_pow_left₀ 10 (by positivity)
  rw [h]
  norm_num

lemma small5 : number 6 < (4 : ℝ) ^ charge 5 := by
  have h : ((4 : ℝ) ^ charge 5) ^ (5 : ℕ) = (4 : ℝ) ^ (4 : ℕ) := by
    rw [← rpow_mul_natCast (x := (4 : ℝ)) (by norm_num)]
    change (4 : ℝ) ^ (charge 5 * 5) = _
    rw [show charge 5 * (5 : ℝ) = ((4 : ℕ) : ℝ) by norm_num [charge], rpow_natCast]
  apply lt_of_pow_lt_pow_left₀ 5 (by positivity)
  rw [h]
  change (4 * cos (π / 6) ^ 2) ^ (5 : ℕ) < (4 : ℝ) ^ (4 : ℕ)
  rw [sq_cos_pi_div_six]
  norm_num

theorem comparison (m : ℕ) (hm : 2 ≤ m) : number (m + 1) ≤ (4 : ℝ) ^ charge m := by
  by_cases h : 6 ≤ m
  · exact large m h
  interval_cases m
  · exact small2.le
  · exact small3.le
  · exact small4.le
  · exact small5.le

theorem scaled_gap : Tendsto
    (fun m : ℕ => (m : ℝ) ^ 2 * ((4 : ℝ) ^ charge m - number (m + 1))) atTop
    (𝓝 (4 * (π ^ 2 - 6 * log 4))) := by
  let a := fun m : ℕ => π / ((m : ℝ) + 1)
  let b := fun m : ℕ => -(6 * log 4) / ((m : ℝ) * ((m : ℝ) + 1))
  let r := fun m : ℕ => 1 - 1 / ((m : ℝ) + 1)
  have hlog : 0 < log (4 : ℝ) := log_pos (by norm_num)
  have hn : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hn1 := tendsto_atTop_add_const_right atTop (1 : ℝ) hn
  have ha : Tendsto a atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hn1.const_div_atTop _, Eventually.of_forall fun m =>
      div_ne_zero pi_ne_zero (by positivity)⟩
  have hb0 : Tendsto b atTop (𝓝 0) := by
    simpa only [b, div_mul_div_comm, mul_one, mul_zero] using
      (hn.const_div_atTop (-(6 * log 4))).mul (hn1.const_div_atTop (1 : ℝ))
  have hb : Tendsto b atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hb0, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hlog.ne')) (by positivity)
  have hr : Tendsto r atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (hn1.const_div_atTop (1 : ℝ))
  have hs : Tendsto (fun m => sin (a m) / a m) atTop (𝓝 1) := by
    have h := ((hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_sin 0)).comp ha)
    simpa [Function.comp_def, slope_def_field] using h
  have he : Tendsto (fun m => (exp (b m) - 1) / b m) atTop (𝓝 1) := by
    have h := ((hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_exp 0)).comp hb)
    simpa [Function.comp_def, slope_def_field] using h
  have hh := (((hs.mul hr).const_mul π).pow 2).add ((he.mul hr).const_mul (-(6 * log 4)))
  have hh' := hh.const_mul (4 : ℝ)
  simp only [mul_one, ← sub_eq_add_neg] at hh'
  apply hh'.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hrm : r m = (m : ℝ) / ((m : ℝ) + 1) := by dsimp [r]; field_simp; ring
  have hSin : π * (sin (a m) / a m * r m) = (m : ℝ) * sin (a m) := by
    rw [hrm]
    dsimp [a]
    field_simp [pi_ne_zero]
  have hExp : -(6 * log 4) * ((exp (b m) - 1) / b m * r m) =
      (m : ℝ) ^ 2 * (exp (b m) - 1) := by
    rw [hrm]
    dsimp [b]
    field_simp [hlog.ne']
  have hcharge : (4 : ℝ) ^ charge m = 4 * exp (b m) := by
    rw [rpow_def_of_pos (by norm_num)]
    have : log 4 * charge m = log 4 + b m := by
      dsimp [charge, b]
      rw [mul_sub, mul_one, ← mul_div_assoc, mul_comm (log 4) 6, neg_div, sub_eq_add_neg]
    rw [this, exp_add, exp_log (by norm_num)]
  have hnum : number (m + 1) = 4 * cos (a m) ^ 2 := by simp [number, a]
  rw [hSin, hExp, hcharge, hnum, mul_pow]
  rw [show sin (a m) ^ 2 = 1 - cos (a m) ^ 2 by linarith [sin_sq_add_cos_sq (a m)]]
  ring

#print axioms comparison
#print axioms scaled_gap

end Beraha

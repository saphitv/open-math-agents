import Mathlib

namespace OMA.S_mo_302352

open Filter Topology

/-- After the constant term is split off, all remaining powers are increasing. -/
theorem coarse_power_domination (n : ℕ) {B d D : ℝ} (hB : 0 ≤ B)
    (hd : 1 ≤ d) (hdD : d ≤ D) :
    (d+B)^n/d ≤ (D+B)^n/D + B^n := by
  have hdp : 0 < d := by linarith
  have hDp : 0 < D := hdp.trans_le hdD
  let P (x : ℝ) := ∑ i ∈ Finset.range n, (x+B)^i * B^(n-1-i)
  have hP {x : ℝ} (hx : 0 < x) : (x+B)^n/x = P x + B^n/x := by
    apply (div_eq_iff hx.ne').mpr
    rw [add_mul, div_mul_cancel₀ _ hx.ne']
    exact (geom_sum₂_mul_add x B n).symm
  have hmono : P d ≤ P D := by
    apply Finset.sum_le_sum
    intro i _
    gcongr
  rw [hP hdp, hP hDp]
  have hone : B^n / d ≤ B^n := div_le_self (pow_nonneg hB n) hd
  have hzero : 0 ≤ B^n / D := by positivity
  linarith

/-- Squeezing the optimal discrepancy constant between the lower cubic-grid
example and the uniform box estimate gives leading coefficient one. -/
theorem sharp_squeeze {C : ℝ → ℝ} {m : ℕ} (hm : 0 < m) (B V M : ℝ)
    (hlo : ∀ᶠ D in atTop, D^m - V/D ≤ C D)
    (hhi : ∀ᶠ D in atTop, C D ≤ max M ((D+B)^(m+1)/D + B^(m+1) + V)) :
    Tendsto (fun D => C D / D^m) atTop (𝓝 1) := by
  have ht : Tendsto (fun D : ℝ => D^m) atTop atTop := tendsto_pow_atTop hm.ne'
  have ht' : Tendsto (fun D : ℝ => D^(m+1)) atTop atTop :=
    tendsto_pow_atTop (Nat.succ_ne_zero _)
  have hLo : Tendsto (fun D : ℝ => 1 - V/D^(m+1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (ht'.const_div_atTop V)
  have hbase : Tendsto (fun D : ℝ => 1 + B/D) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_id.const_div_atTop B)
  have hHi : Tendsto (fun D : ℝ => max (M/D^m)
      ((1+B/D)^(m+1) + (B^(m+1)+V)/D^m)) atTop (𝓝 1) := by
    simpa using (ht.const_div_atTop M).max ((hbase.pow (m+1)).add (ht.const_div_atTop (B^(m+1)+V)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hLo hHi
  · filter_upwards [hlo, eventually_gt_atTop (0 : ℝ)] with D h hD
    apply (le_div_iff₀ (pow_pos hD m)).2
    calc
      _ = D^m - V/D := by field_simp; ring
      _ ≤ _ := h
  · filter_upwards [hhi, eventually_gt_atTop (0 : ℝ)] with D h hD
    have hu : ((D+B)^(m+1)/D + B^(m+1)+V) / D^m =
        (1+B/D)^(m+1) + (B^(m+1)+V)/D^m := by
      rw [show 1+B/D = (D+B)/D by field_simp, div_pow]
      field_simp
      ring
    rw [← hu]
    rcases le_total M ((D+B)^(m+1)/D + B^(m+1) + V) with l | l
    · exact (div_le_div_of_nonneg_right (h.trans_eq (max_eq_right l)) (by positivity)).trans (le_max_right _ _)
    · exact (div_le_div_of_nonneg_right (h.trans_eq (max_eq_left l)) (by positivity)).trans (le_max_left _ _)

/-- In dimension one, eventual boundedness and monotonicity give a finite
positive limiting coefficient as soon as there is a positive lower example. -/
theorem bounded_mono_positive_limit {C : ℝ → ℝ} (hmono : Monotone C)
    (hb : BddAbove (Set.range C)) (hp : ∃ x, 0 < C x) :
    ∃ k : ℝ, 0 < k ∧ Tendsto (fun D => C D / k) atTop (𝓝 1) := by
  obtain ⟨x, hx⟩ := hp
  have hk : 0 < ⨆ t, C t := hx.trans_le (le_ciSup hb x)
  refine ⟨_, hk, ?_⟩
  simpa [hk.ne'] using (tendsto_atTop_ciSup hmono hb).div_const (⨆ t, C t)

end OMA.S_mo_302352

#print axioms OMA.S_mo_302352.coarse_power_domination
#print axioms OMA.S_mo_302352.sharp_squeeze
#print axioms OMA.S_mo_302352.bounded_mono_positive_limit

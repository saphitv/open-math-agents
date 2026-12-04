import OMAReductions.R_riemannZeta_distinct_prop_one_hundred_R2

namespace OMA.ZetaDistinctDensity

open ZetaZeros Filter
open OMA.R_riemannZeta_distinct_prop_one_hundred_R2 (H2)

/-- A density bound in integer form is an upper bound on the excess multiplicity. -/
theorem estimate_iff_defect {j n d : ℕ} (hj : 1 ≤ j) (hd : d ≤ n) :
    (j - 1) * n ≤ j * d ↔ j * (n - d) ≤ n := by
  have hsplit : j * (n - d) + j * d = j * n := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hd]
  have hscale : (j - 1) * n + n = j * n := calc
    _ = (j - 1) * n + 1 * n := by rw [one_mul]
    _ = _ := by rw [← Nat.add_mul, Nat.sub_add_cancel hj]
  omega

/-- Estimates need only be proved along an unbounded set of cutoffs. -/
theorem h2_of_unbounded_cutoffs (s : Set ℕ)
    (hs : ∀ j : ℕ, ∃ k ∈ s, j ≤ k)
    (h : ∀ k ∈ s, ∀ᶠ T : ℝ in atTop,
      (k - 1) * N riemannZeta T (2 * T) ≤ k * Nd riemannZeta T (2 * T)) : H2 := by
  intro j hj
  obtain ⟨k, hk, hjk⟩ := hs j
  apply eventually_atTop.mp
  filter_upwards [h k hk] with T hT
  let n := N riemannZeta T (2 * T)
  let d := Nd riemannZeta T (2 * T)
  change (k - 1) * n ≤ k * d at hT
  change (j - 1) * n ≤ j * d
  by_cases hdn : d ≤ n
  · exact (estimate_iff_defect hj hdn).mpr
      ((Nat.mul_le_mul_right (n - d) hjk).trans
        ((estimate_iff_defect (hj.trans hjk) hdn).mp hT))
  · exact (Nat.mul_le_mul_right n (Nat.sub_le j 1)).trans
      (Nat.mul_le_mul_left j (le_of_lt (lt_of_not_ge hdn)))

/-- A cumulative estimate at cutoff C*j transfers to a subwindow at cutoff j
when its total count is at least 1/C of the cumulative total. -/
theorem estimate_of_cumulative {C j n d n₀ d₀ n₁ d₁ : ℕ}
    (hC : 1 ≤ C) (hj : 1 ≤ j) (hn : n₁ = n₀ + n) (hd : d₁ = d₀ + d)
    (h₀ : d₀ ≤ n₀) (hg : n₁ ≤ C * n) (h : (C * j - 1) * n₁ ≤ C * j * d₁) :
    (j - 1) * n ≤ j * d := by
  by_cases hdn : d ≤ n
  · have h₁ : d₁ ≤ n₁ := by omega
    have hsmall : n - d ≤ n₁ - d₁ := by omega
    have hCj : 1 ≤ C * j := Nat.mul_pos hC hj
    have hbound : C * (j * (n - d)) ≤ C * n := by
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_left (C * j) hsmall).trans
        (((estimate_iff_defect hCj h₁).mp h).trans hg)
    exact (estimate_iff_defect hj hdn).mpr (Nat.le_of_mul_le_mul_left hbound hC)
  · exact (Nat.mul_le_mul_right n (Nat.sub_le j 1)).trans
      (Nat.mul_le_mul_left j (le_of_lt (lt_of_not_ge hdn)))

/-- Cumulative distinct-zero bounds imply the dyadic assignment once the
two counts split additively and the cumulative count has controlled growth. -/
theorem h2_of_cumulative {C : ℕ} (hC : 1 ≤ C)
    (hsplit : ∀ᶠ T : ℝ in atTop,
      N riemannZeta 0 (2 * T) = N riemannZeta 0 T + N riemannZeta T (2 * T) ∧
      Nd riemannZeta 0 (2 * T) = Nd riemannZeta 0 T + Nd riemannZeta T (2 * T) ∧
      Nd riemannZeta 0 T ≤ N riemannZeta 0 T ∧
      N riemannZeta 0 (2 * T) ≤ C * N riemannZeta T (2 * T))
    (hcum : ∀ k : ℕ, 1 ≤ k → ∀ᶠ T : ℝ in atTop,
      (k - 1) * N riemannZeta 0 T ≤ k * Nd riemannZeta 0 T) : H2 := by
  intro j hj
  have hdbl : Tendsto (fun T : ℝ => 2 * T) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  apply eventually_atTop.mp
  filter_upwards [hsplit, hdbl.eventually (hcum (C * j) (Nat.mul_pos hC hj))] with T hT hc
  exact estimate_of_cumulative hC hj hT.1 hT.2.1 hT.2.2.1 hT.2.2.2 hc

end OMA.ZetaDistinctDensity
#print axioms OMA.ZetaDistinctDensity.estimate_iff_defect
#print axioms OMA.ZetaDistinctDensity.h2_of_unbounded_cutoffs
#print axioms OMA.ZetaDistinctDensity.estimate_of_cumulative
#print axioms OMA.ZetaDistinctDensity.h2_of_cumulative

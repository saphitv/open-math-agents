import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1
-- Credit: @saphitv
-- H1 := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],     (∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) s) ∧     ∀ r : ℚ, ∃ L : ℂ → ℂ, Differentiable ℂ L ∧       (∃ M : ℝ, ∀ s : ℂ, s.re ∈ Set.Icc (0 : ℝ) 2 → ‖L s‖ ≤ M) ∧       ∀ s : ℂ, 3 / 2 < s.re →         L s = ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *           LSeries (fun n : ℕ ↦ (E.LFunction n : ℂ) *             Complex.exp (2 * Real.pi * Complex.I * n * ((r : ℝ) : ℂ))) s

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1.H1 := by
  sorry


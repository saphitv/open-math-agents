import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2: hypothesis H2 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1
-- Credit: @saphitv
-- H2 := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],     ¬ ∃ x : ℕ → E.tateShafarevich, x 0 ≠ 0 ∧ 2 • x 0 = 0 ∧ ∀ n, 2 • x (n + 1) = x n

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1.H2 := by
  sorry


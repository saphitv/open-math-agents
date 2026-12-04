import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1

-- Step NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H2: hypothesis H2 of reduction NavierStokes.navier_stokes_existence_and_smoothness_R3.R1
-- Credit: @saphitv
-- H2 := ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →     ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),       ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =           Δ (v · t) x - gradient (p · t) x) ∧         (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧         ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧         ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',           eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →       ∃ M : ℝ, ∀ x, ∀ t ∈ Ico 0 T, ‖v x t‖ ≤ M

theorem OMA.solution : OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1.H2 := by
  sorry


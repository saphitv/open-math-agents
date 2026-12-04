import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H2_R1_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R3.H1.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R3.H1.R1.H2.R1.H1.R1
-- Credit: @saphitv
-- H2 := ∀ k : ℕ, 5 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧     ∀ᶠ m : ℕ in atTop,       (r k (2 ^ m) : ℝ) ≤ C * (2 : ℝ) ^ m * Real.exp (-c * (m : ℝ) ^ ε)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H2_R1_H1_R1.H2 := by
  sorry


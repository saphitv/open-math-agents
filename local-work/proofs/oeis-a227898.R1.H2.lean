import OMAReductions.R_oeis_a227898_R1

-- Step oeis-a227898.R1.H2: hypothesis H2 of reduction oeis-a227898.R1
-- Credit: @saphitv
-- H2 := ∀ n : ℕ, 5 < n → 906 < n →     ∃ p : ℕ, p.Prime ∧ p < n ∧ (p + 6).Prime ∧ (n + (n - p) ^ 2).Prime

theorem OMA.solution : OMA.R_oeis_a227898_R1.H2 := by
  sorry


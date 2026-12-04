import OMAReductions.R_Erdos32_erdos_32_R1

-- Step Erdos32.erdos_32.R1.H1: hypothesis H1 of reduction Erdos32.erdos_32.R1
-- Credit: @saphitv
-- H1 := ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,     ∃ B : Finset ℕ,       (∀ a ∈ B, 2 ^ (2 ^ j) ≤ a) ∧       (B.card : ℝ) ≤ ε * ((2 ^ j : ℕ) : ℝ) ^ 2 ∧       (((Finset.Ico (2 ^ (2 ^ (j + 1))) (2 ^ (2 ^ (j + 2)))).filter         (fun n => Even n ∧ ¬ ∃ p, p.Prime ∧ ∃ a ∈ B, n = p + a)).card : ℝ) ≤         ε * ((2 ^ j : ℕ) : ℝ) ^ 2

theorem OMA.solution : OMA.R_Erdos32_erdos_32_R1.H1 := by
  sorry


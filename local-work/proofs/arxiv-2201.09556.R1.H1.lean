import OMAReductions.R_arxiv_2201_09556_R1

-- Step arxiv-2201.09556.R1.H1: hypothesis H1 of reduction arxiv-2201.09556.R1
-- Credit: @saphitv
-- H1 := ∀ (α : Type) [Fintype α], Fintype.card α = 2 → ∀ (u : ℕ → α) (C : ℕ), 2 ≤ C →     (∀ n : ℕ, HasPalFactorization C (List.ofFn fun i : Fin n => u i)) → UltPeriodic u

theorem OMA.solution : OMA.R_arxiv_2201_09556_R1.H1 := by
  sorry


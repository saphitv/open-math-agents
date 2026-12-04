import OMAReductions.R_Schinzel_schinzel_conjecture_R1

-- Step Schinzel.schinzel_conjecture.R1.H2: hypothesis H2 of reduction Schinzel.schinzel_conjecture.R1
-- Credit: @saphitv
-- H2 := ∀ fs : Finset ℤ[X], (∀ f ∈ fs, BunyakovskyCondition f) → SchinzelCondition fs →     ¬ (fs.card ≤ 1 ∧ ∀ f ∈ fs, f.natDegree = 1) →     Infinite {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime}

theorem OMA.solution : OMA.R_Schinzel_schinzel_conjecture_R1.H2 := by
  sorry


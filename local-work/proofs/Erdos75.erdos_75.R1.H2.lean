import OMAReductions.R_Erdos75_erdos_75_R1

-- Step Erdos75.erdos_75.R1.H2: hypothesis H2 of reduction Erdos75.erdos_75.R1
-- Credit: @saphitv
-- H2 := ∃ (V : Type) (G : SimpleGraph V),     G.chromaticCardinal = ℵ_ 1 ∧     #V = ℵ_ 1 ∧     ∀ k : ℕ, 1 ≤ k →       ∀ᶠ n : ℕ in atTop, ∀ S : Finset V,         S.card = n →         ∃ I : Finset V,           I ⊆ S ∧           G.IsIndepSet (I : Set V) ∧           (I.card : ℝ) > (n : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ))

theorem OMA.solution : OMA.R_Erdos75_erdos_75_R1.H2 := by
  sorry


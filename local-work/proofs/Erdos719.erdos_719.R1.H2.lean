import OMAReductions.R_Erdos719_erdos_719_R1

-- Step Erdos719.erdos_719.R1.H2: hypothesis H2 of reduction Erdos719.erdos_719.R1
-- Credit: @saphitv
-- H2 := ∀ r : ℕ, 3 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),     H.IsUniform r → ∃ D : Finset (Finset (Fin n)),       H.IsCompleteHypergraphDecomposition r D ∧         D.card ≤ Hypergraph.cliqueExtremalNumber n r (r + 1)

theorem OMA.solution : OMA.R_Erdos719_erdos_719_R1.H2 := by
  sorry


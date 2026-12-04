import OMAReductions.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2

-- Step SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture.R2.H2: hypothesis H2 of reduction SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture.R2
-- Credit: @saphitv
-- H2 := ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj], T.IsTree →     (∀ a b c : V, a ≠ b → (∀ x, T.Adj a x ↔ x = c) → ¬ (∀ x, T.Adj b x ↔ x = c)) →     (∃ z : V, 3 ≤ T.degree z) → ∃ D : Digraph V, D.IsOrientation T ∧       ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W)         [DecidableRel G.Adj], G.IsTournament → D.homDensity G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card

theorem OMA.solution : OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R2.H2 := by
  sorry


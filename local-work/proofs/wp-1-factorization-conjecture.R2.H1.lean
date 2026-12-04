import OMAReductions.R_wp_1_factorization_conjecture_R2

-- Step wp-1-factorization-conjecture.R2.H1: hypothesis H1 of reduction wp-1-factorization-conjecture.R2
-- Credit: @saphitv
-- H1 := ∀ n : ℕ, Odd n → 3 ≤ n →     ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj],       G.IsRegularOfDegree n → Nonempty (G.lineGraph.Coloring (Fin n))

theorem OMA.solution : OMA.R_wp_1_factorization_conjecture_R2.H1 := by
  sorry


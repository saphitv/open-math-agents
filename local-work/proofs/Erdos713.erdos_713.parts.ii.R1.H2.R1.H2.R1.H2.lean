import OMAReductions.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1

-- Step Erdos713.erdos_713.parts.ii.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos713.erdos_713.parts.ii.R1.H2.R1.H2.R1
-- Credit: @saphitv
-- H2 := ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.Connected → G.IsBipartite →     (∀ v, 2 ≤ G.degree v) →     (∀ R : Finset (Fin q), (∀ u v, G.Adj u v → (u ∈ R ↔ v ∉ R)) →       ∃ v ∉ R, 3 ≤ G.degree v) →     ∀ α : ℝ, α ∈ Set.Ioo (3/2:ℝ) 2 →       (fun n : ℕ => (extremalNumber n G : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)^α) →       ¬ (fun n : ℕ => (extremalNumber n G : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)^α) →       α ∈ Set.range ((↑) : ℚ → ℝ)

theorem OMA.solution : OMA.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1.H2 := by
  sorry


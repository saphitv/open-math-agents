import OMAReductions.R_oeis_a216590_R1

-- Step oeis-a216590.R1.H1: hypothesis H1 of reduction oeis-a216590.R1
-- Credit: @saphitv
-- H1 := let exceptional := (Finset.range (5082095279+1)).filter fun p => p.Prime ∧ ∀ t ∈ Finset.Icc 1 (p/1470), ¬ (∀ i ∈ Finset.Icc 1 7, (p-i*(210*t)).Prime)   exceptional.card = 5254157 ∧ 5082095279 ∈ exceptional

theorem OMA.solution : OMA.R_oeis_a216590_R1.H1 := by
  sorry


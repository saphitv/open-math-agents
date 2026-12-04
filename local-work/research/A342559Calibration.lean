import Mathlib

/-!
# A342559: Record packing densities in a spherical shell

Source: https://oeis.org/A342559
Credit: @saphitv

Scale the arrangement so that the centers lie on the unit sphere. Balls of radius
`r` have disjoint interiors when their centers are pairwise at distance at least
`2*r`. They touch the outer sphere of radius `1+r` and occupy the layer down to
radius `1-r`. The common volume factor `4π/3` cancels from the density.
-/

namespace OMA.S_oeis_a342559

/-- The largest feasible radius (as a supremum) for balls centered on the unit sphere. -/
noncomputable def packingRadius (n : ℕ) : ℝ :=
  sSup {r ∈ Set.Icc (0 : ℝ) 1 |
    ∃ c : Fin n → EuclideanSpace ℝ (Fin 3),
      (∀ i, ‖c i‖ = 1) ∧ ∀ i j, i ≠ j → 2 * r ≤ dist (c i) (c j)}

/-- Volume of the packed balls divided by the volume of their spherical layer. -/
noncomputable def shellDensity (n : ℕ) : ℝ :=
  let r := packingRadius n
  n * r^3 / ((1+r)^3 - (1-r)^3)

/-- A strict density record among ball counts starting at two, as in A342559. -/
def IsRecord (n : ℕ) : Prop :=
  2 ≤ n ∧ ∀ m : ℕ, 2 ≤ m → m < n → shellDensity m < shellDensity n

theorem two_ball_radius : packingRadius 2 = 1 := by
  unfold packingRadius
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨⟨by norm_num, le_rfl⟩, ?_⟩
    let u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    have hn : ‖u‖ = 1 := by simp [u, EuclideanSpace.single]
    have hd : dist u (-u) = 2 := by
      rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ u, norm_smul, hn]
      norm_num
    refine ⟨fun i => if i = 0 then u else -u, ?_, ?_⟩
    · intro i
      by_cases hi : i = 0 <;> simp [hi, hn]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [dist_comm]
  · intro r hr
    exact hr.1.2

theorem two_ball_density : shellDensity 2 = 1 / 4 := by
  norm_num [shellDensity, two_ball_radius]

#print axioms two_ball_density
end OMA.S_oeis_a342559

import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1

-- Reduction NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H2.R1 of step NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H2
-- Credit: @saphitv

/-!
A terminal critical-norm criterion and an interior spatial estimate for
the unforced three-dimensional Navier–Stokes problem.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian

/-- The open estimate: arbitrarily late time slices have bounded critical norm. -/
def H1 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
      ∃ B : ℝ, ∀ s ∈ Ico 0 T, ∃ t ∈ Ico s T,
        eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal B

/-- Terminal blow-up criterion in the registered solution class, modeled on
Seregin (2012), arXiv:1104.3615. The critical norm escapes every finite
bound if the velocity is unbounded in every terminal time interval. -/
def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
      (∀ s ∈ Ico 0 T, ∀ M : ℝ, ∃ x, ∃ t ∈ Ico s T, M < ‖v x t‖) →
      ∀ B : ℝ, ∃ s ∈ Ico 0 T, ∀ t ∈ Ico s T,
        ENNReal.ofReal B < eLpNorm (v · t) 3 volume

/-- A spatial Sobolev estimate, independent of the evolution equation.
A common bound on the zeroth and second derivative norms gives a common
pointwise bound for smooth vector fields in three dimensions. -/
def H3 : Prop := ∀ C : ℝ, ∃ A : ℝ, ∀ f : ℝ³ → ℝ³, ContDiff ℝ ∞ f →
    eLpNorm (iteratedFDeriv ℝ 0 f) 2 volume ≤ ENNReal.ofReal C →
    eLpNorm (iteratedFDeriv ℝ 2 f) 2 volume ≤ ENNReal.ofReal C →
    ∀ x, ‖f x‖ ≤ A


theorem main : H1 → H2 → H3 → OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1.H2 := by
  intro late criterion sobolev u₀ hu T hT v p h
  obtain ⟨B, good⟩ := late u₀ hu T hT v p h
  have tail : ∃ s ∈ Ico 0 T, ∃ M : ℝ, ∀ x, ∀ t ∈ Ico s T, ‖v x t‖ ≤ M := by
    by_contra! blowup
    obtain ⟨s, hs, large⟩ := criterion u₀ hu T hT v p h blowup B
    obtain ⟨t, ht, small⟩ := good s hs
    exact (large t ht).not_ge small
  obtain ⟨s, hs, M, hM⟩ := tail
  obtain ⟨_, _, _, smooth, _, bounds⟩ := h
  obtain ⟨C₀, h₀⟩ := bounds 0 s hs.2
  obtain ⟨C₂, h₂⟩ := bounds 2 s hs.2
  obtain ⟨A, hA⟩ := sobolev (max C₀ C₂)
  refine ⟨max A M, fun x t ht => ?_⟩
  by_cases hst : s ≤ t
  · exact (hM x t ⟨hst, ht.2⟩).trans (le_max_right _ _)
  · have hearly : t ∈ Icc 0 s := ⟨ht.1, le_of_not_ge hst⟩
    have slice : ContDiffOn ℝ ∞ (fun y : ℝ³ => (↿v) (y, t)) univ :=
      smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun y _ => ⟨mem_univ _, ht⟩)
    exact (hA (v · t) (contDiffOn_univ.mp slice)
      ((h₀ t hearly).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      ((h₂ t hearly).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))) x).trans
      (le_max_left _ _)

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1

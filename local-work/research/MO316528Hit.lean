import Mathlib

namespace OMA.S_mo_316528

open MeasureTheory
open scoped ENNReal

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Number of nonzero lattice points in a closed ball. -/
noncomputable def pointCount {n : ℕ} (L : Submodule ℤ (Space n)) (c : Space n) (r : ℝ) : ℝ≥0∞ :=
  Measure.count {z : L | (z : Space n) ≠ 0 ∧ dist (z : Space n) c ≤ r}

/-- Siegel's mean-value identity for ball indicators, in units for which the
lattice covolume is the volume of the Euclidean unit ball. -/
def BallMean {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (L : Ω → Submodule ℤ (Space n)) : Prop :=
  ∀ c : Space n, ∀ r : ℝ, 0 < r →
    (∫⁻ ω, pointCount (L ω) c r ∂μ) = (ENNReal.ofReal r)^n

noncomputable def ballLaw (n : ℕ) (R : ℝ) : Measure (Space n) :=
  (volume (Metric.ball (0 : Space n) R))⁻¹ • volume.restrict (Metric.ball (0 : Space n) R)

/-- The formula displayed in the question, with the value zero at the origin. -/
noncomputable def radial {n : ℕ} (x : Space n) : Space n :=
  ((‖x‖ - 2 * (⌊‖x‖ / 2⌋ : ℤ)) / ‖x‖) • x

theorem selected_hit_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (L : Ω → Submodule ℤ (Space n)) (hmean : BallMean μ L)
    (c : Space n) {r : ℝ} (hr : 0 < r) (u : Ω → Space n) (hu : Measurable u)
    (hL : ∀ ω, u ω ∈ L ω) :
    μ {ω | u ω ≠ 0 ∧ dist (u ω) c ≤ r} ≤ (ENNReal.ofReal r)^n := by
  let s := {ω | u ω ≠ 0 ∧ dist (u ω) c ≤ r}
  have hs : MeasurableSet s :=
    (measurableSet_eq_fun hu measurable_const).compl.inter
      (measurableSet_le (hu.dist measurable_const) measurable_const)
  change μ s ≤ _
  rw [← hmean c r hr, ← lintegral_indicator_one hs]
  apply lintegral_mono
  intro ω
  by_cases hω : ω ∈ s
  · rw [Set.indicator_of_mem hω]
    let v : L ω := ⟨u ω, hL ω⟩
    change 1 ≤ Measure.count {z : L ω | (z : Space n) ≠ 0 ∧ dist (z : Space n) c ≤ r}
    rw [← Measure.count_singleton v]
    exact measure_mono (Set.singleton_subset_iff.mpr hω)
  · simp [Set.indicator_of_notMem hω]

theorem exceptional_fraction_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ≥0∞) (hf : Measurable f) {A : ℝ≥0∞}
    (hA : (∫⁻ ω, f ω ∂μ) ≤ A) {η : ℝ} (hη : 0 < η) :
    μ {ω | ENNReal.ofReal η ≤ f ω} ≤ A / ENNReal.ofReal η := by
  exact (meas_ge_le_lintegral_div hf.aemeasurable
    (ENNReal.ofReal_pos.mpr hη).ne' ENNReal.ofReal_ne_top).trans
      (by gcongr)

end OMA.S_mo_316528
#print axioms OMA.S_mo_316528.selected_hit_le
#print axioms OMA.S_mo_316528.exceptional_fraction_le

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

theorem ballLaw_prob (n : ℕ) {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (ballLaw n R) := by
  constructor
  rw [ballLaw, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel (Metric.measure_ball_pos volume _ hR).ne' measure_ball_lt_top.ne]

theorem ballLaw_ae_mem (n : ℕ) (R : ℝ) :
    ∀ᵐ x ∂ballLaw n R, x ∈ Metric.ball 0 R :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_ball) _

theorem ballLaw_cell_le (n : ℕ) {R : ℝ} (hR : 0 < R) (C : Set (Space n))
    (hC : volume C ≤ volume (Metric.ball (0 : Space n) 1)) :
    ballLaw n R C ≤ ((ENNReal.ofReal R)^n)⁻¹ := by
  let V := volume (Metric.ball (0 : Space n) 1)
  have hpos : V ≠ 0 := (Metric.measure_ball_pos volume _ zero_lt_one).ne'
  have hfin : V ≠ ⊤ := measure_ball_lt_top.ne
  have hvol : volume (Metric.ball (0 : Space n) R) = (ENNReal.ofReal R)^n * V := by
    rw [Measure.addHaar_ball_of_pos volume _ hR, ENNReal.ofReal_pow hR.le, finrank_euclideanSpace_fin]
  rw [ballLaw, Measure.smul_apply, smul_eq_mul, hvol]
  calc
    _ ≤ ((ENNReal.ofReal R)^n * V)⁻¹ * V :=
      mul_le_mul_right ((Measure.restrict_le_self C).trans hC) _
    _ = _ := by
      rw [ENNReal.mul_inv (Or.inr hfin) (Or.inr hpos), mul_assoc, ENNReal.inv_mul_cancel hpos hfin, mul_one]

theorem slice_joint {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : Set (Ω × X)) (hS : MeasurableSet S) :
    μ.prod ν S = ∫⁻ x, μ {ω | (ω,x) ∈ S} ∂ν :=
  Measure.prod_apply_symm hS

theorem slice_swap {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : Set (Ω × X)) (hS : MeasurableSet S) :
    (∫⁻ ω, ν {x | (ω,x) ∈ S} ∂μ) = ∫⁻ x, μ {ω | (ω,x) ∈ S} ∂ν :=
  (Measure.prod_apply hS).symm.trans (Measure.prod_apply_symm hS)

theorem slice_bound {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : Set (Ω × X)) (hS : MeasurableSet S) {b : ℝ≥0∞}
    (h : ∀ᵐ x ∂ν, μ {ω | (ω,x) ∈ S} ≤ b) :
    (∫⁻ ω, ν {x | (ω,x) ∈ S} ∂μ) ≤ b := by
  rw [slice_swap μ ν S hS]
  simpa using lintegral_mono_ae h

#print axioms ballLaw_cell_le
#print axioms slice_bound
end OMA.S_mo_316528

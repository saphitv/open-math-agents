import Mathlib

noncomputable section

open MeasureTheory Set Filter Topology
namespace OMA.S_mo_320492

def hinge (a b x : ℝ) : ℝ := if 0 < x then a*x else b*x

noncomputable def plusMass (μ : MeasureTheory.Measure ℝ) : ℝ := μ.real (Set.Ioi 0)
noncomputable def minusMass (μ : MeasureTheory.Measure ℝ) : ℝ := μ.real (Set.Iio 0)
noncomputable def plusMoment (μ : MeasureTheory.Measure ℝ) : ℝ :=
  ∫ x in Set.Ioi 0, x^2 ∂μ
noncomputable def minusMoment (μ : MeasureTheory.Measure ℝ) : ℝ :=
  ∫ x in Set.Iio 0, x^2 ∂μ

private theorem hinge_deriv_pos (a b x : ℝ) (hx : 0 < x) : deriv (hinge a b) x = a := by
  have he : hinge a b =ᶠ[𝓝 x] (fun y => a * y) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [hinge, hy]
  rw [he.deriv_eq]
  simp

private theorem hinge_deriv_neg (a b x : ℝ) (hx : x < 0) : deriv (hinge a b) x = b := by
  have he : hinge a b =ᶠ[𝓝 x] (fun y => b * y) := by
    filter_upwards [gt_mem_nhds hx] with y hy
    simp [hinge, not_lt.mpr hy.le]
  rw [he.deriv_eq]
  simp

private theorem split_energy (μ : Measure ℝ) (hzero : μ {0} = 0) (f g h : ℝ → ℝ)
    (hg : Integrable g μ) (hh : Integrable h μ)
    (hp : ∀ x, 0 < x → f x = g x) (hn : ∀ x, x < 0 → f x = h x) :
    ∫ x, f x ∂μ = (∫ x in Ioi 0, g x ∂μ) + ∫ x in Iio 0, h x ∂μ := by
  have hne : ∀ᵐ x ∂μ, x ≠ 0 := by simpa [ae_iff] using hzero
  calc
    _ = ∫ x, (Ioi 0).indicator g x + (Iio 0).indicator h x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hne] with x hx
      rcases lt_or_gt_of_ne hx with hn' | hp'
      · simp [hn _ hn', indicator_of_mem, indicator_of_notMem, hn', not_lt.mpr hn'.le]
      · simp [hp _ hp', indicator_of_mem, indicator_of_notMem, hp', not_lt.mpr hp'.le]
    _ = _ := by rw [integral_add (hg.indicator measurableSet_Ioi) (hh.indicator measurableSet_Iio),
                      integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Iio]

theorem hinge_energies (μ : Measure ℝ) [IsFiniteMeasure μ] (hzero : μ {0} = 0)
    (h2 : Integrable (fun x : ℝ => x^2) μ) (a b c d : ℝ) :
    (∫ x, (deriv (hinge a b) x - deriv (hinge c d) x)^2 ∂μ) =
      (a-c)^2 * plusMass μ + (b-d)^2 * minusMass μ ∧
    (∫ x, (hinge a b x - hinge c d x)^2 ∂μ) =
      (a-c)^2 * plusMoment μ + (b-d)^2 * minusMoment μ := by
  constructor
  · rw [split_energy μ hzero _ (fun _ => (a-c)^2) (fun _ => (b-d)^2)
          (integrable_const _) (integrable_const _)
          (fun x hx => by simp [hinge_deriv_pos _ _ x hx])
          (fun x hx => by simp [hinge_deriv_neg _ _ x hx])]
    simp [plusMass, minusMass, smul_eq_mul, mul_comm]
  · rw [split_energy μ hzero _ (fun x => (a-c)^2 * x^2) (fun x => (b-d)^2 * x^2)
          (h2.const_mul _) (h2.const_mul _)
          (fun x hx => by simp [hinge, hx, ← sub_mul, mul_pow])
          (fun x hx => by simp [hinge, not_lt.mpr hx.le, ← sub_mul, mul_pow])]
    simp only [integral_const_mul, plusMoment, minusMoment]

end OMA.S_mo_320492
#print axioms OMA.S_mo_320492.hinge_energies

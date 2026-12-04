import Mathlib

namespace OMA.S_mo_301425

abbrev timeInterval := Set.Icc (0 : ℝ) 1

/-- Arc length on the unit interval, measured by total variation. -/
noncomputable def arcLength {E : Type*} [PseudoMetricSpace E] (p : ℝ → E) : ℝ :=
  (eVariationOn p timeInterval).toReal

def CurveIn {E : Type*} [PseudoMetricSpace E] (M : Set E) (p : ℝ → E) : Prop :=
  ContinuousOn p timeInterval ∧ Set.MapsTo p timeInterval M ∧ BoundedVariationOn p timeInterval

private theorem segment_variation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : eVariationOn (fun t : ℝ => t • v) timeInterval = ‖v‖₊ := by
  have hl : LipschitzWith ‖v‖₊ (fun t : ℝ => t • v) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [dist_eq_norm, ← sub_smul, norm_smul, mul_comm]
  apply le_antisymm
  · have h := hl.lipschitzOnWith.comp_eVariationOn_le (Set.mapsTo_univ id timeInterval)
    simpa [timeInterval, eVariationOn_id_Icc] using h
  · have h := eVariationOn.edist_le (fun t : ℝ => t • v)
      (show (1 : ℝ) ∈ timeInterval by constructor <;> norm_num)
      (show (0 : ℝ) ∈ timeInterval by constructor <;> norm_num)
    simpa [enorm_eq_nnnorm] using h

private theorem segment_arcLength {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : arcLength (fun t : ℝ => t • v) = ‖v‖ := by
  simp [arcLength, segment_variation]

private theorem segment_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : CurveIn Set.univ (fun t : ℝ => t • v) :=
  ⟨(continuous_id.smul continuous_const).continuousOn, Set.mapsTo_univ _ _, by
    simp [BoundedVariationOn, segment_variation]⟩

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def planeStretch (a b : ℝ) : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => WithLp.toLp 2 (fun i : Fin 2 => (if i = 0 then b else a) * v i)
    map_add' := by intro v w; ext i; change _ * (v i + w i) = _; exact mul_add _ _ _
    map_smul' := by intro r v; ext i; change _ * (r * v i) = r * (_ * v i); ring }

private theorem planeStretch_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (v : Plane) :
    a * ‖v‖ ≤ ‖planeStretch a b v‖ ∧ ‖planeStretch a b v‖ ≤ b * ‖v‖ := by
  have hv : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hw : ‖planeStretch a b v‖ ^ 2 = (b * v 0) ^ 2 + (a * v 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rfl
  have hab' : a ^ 2 ≤ b ^ 2 := by nlinarith
  have h₀ := mul_le_mul_of_nonneg_right hab' (sq_nonneg (v 0))
  have h₁ := mul_le_mul_of_nonneg_right hab' (sq_nonneg (v 1))
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow, hv, hw]
    nlinarith
  · apply le_of_sq_le_sq _ (mul_nonneg (ha.le.trans hab) (norm_nonneg _))
    rw [mul_pow, hv, hw]
    nlinarith

theorem affine_sharp {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (p q : ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ v, a * ‖v‖ ≤ ‖T v‖ ∧ ‖T v‖ ≤ b * ‖v‖) ∧
      CurveIn Set.univ p ∧ CurveIn Set.univ q ∧ arcLength p = 1 ∧ arcLength q = 1 ∧
        arcLength (T ∘ p) = b ∧ arcLength (T ∘ q) = a := by
  let u : Plane := PiLp.single 2 0 (1 : ℝ)
  let v : Plane := PiLp.single 2 1 (1 : ℝ)
  have hu : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
  have hv : ‖v‖ = 1 := by simp [v, PiLp.norm_single]
  have hTu : planeStretch a b u = b • u := by
    ext i
    change (if i = 0 then b else a) * u i = b * u i
    fin_cases i <;> simp [u]
  have hTv : planeStretch a b v = a • v := by
    ext i
    change (if i = 0 then b else a) * v i = a * v i
    fin_cases i <;> simp [v]
  refine ⟨planeStretch a b, (fun t => t • u), (fun t => t • v),
    planeStretch_bounds ha hab, segment_curve u, segment_curve v,
    (segment_arcLength u).trans hu, (segment_arcLength v).trans hv, ?_, ?_⟩
  · simp only [Function.comp_def, map_smul, hTu, segment_arcLength, norm_smul, hu,
      Real.norm_eq_abs, abs_of_pos (ha.trans_le hab), mul_one]
  · simp only [Function.comp_def, map_smul, hTv, segment_arcLength, norm_smul, hv,
      Real.norm_eq_abs, abs_of_pos ha, mul_one]

end OMA.S_mo_301425

#print axioms OMA.S_mo_301425.affine_sharp

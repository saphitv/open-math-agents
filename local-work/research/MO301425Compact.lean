import Mathlib

namespace OMA.S_mo_301425

/-- Uniform lower and upper stretch on a compact field of injective differentials. -/
theorem compact_stretch_bounds {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M : Set E} {J : E → E →L[ℝ] F} (hM : IsCompact M) (hJ : ContinuousOn J M)
    (hi : ∀ x ∈ M, Function.Injective (J x)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ x ∈ M, ∀ v : E, a * ‖v‖ ≤ ‖J x v‖ ∧ ‖J x v‖ ≤ b * ‖v‖ := by
  let T := M ×ˢ Metric.sphere (0 : E) 1
  let u := fun p : E × E => ‖J p.1 p.2‖
  have hcompact : IsCompact T := hM.prod (isCompact_sphere _ _)
  have hju : ContinuousOn (fun p : E × E => J p.1) T :=
    hJ.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hcont : ContinuousOn u T := (hju.clm_apply continuous_snd.continuousOn).norm
  have hpos (p : E × E) (hp : p ∈ T) : 0 < u p := by
    apply norm_pos_iff.mpr
    intro h
    have hn : p.2 = 0 := hi p.1 hp.1 (h.trans (map_zero _).symm)
    have hnorm : ‖p.2‖ = 1 := by simpa using hp.2
    simp [hn] at hnorm
  have hunit (x : E) (hx : x ∈ M) (v : E) (hv : v ≠ 0) :
      (x, (‖v‖⁻¹ : ℝ) • v) ∈ T :=
    ⟨hx, by simpa using norm_smul_inv_norm (𝕜 := ℝ) hv⟩
  by_cases hne : T.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn hne hcont
    obtain ⟨q, hq, hmax⟩ := hcompact.exists_isMaxOn hne hcont
    refine ⟨u p, u q, hpos p hp, hpos q hq, fun x hx v => ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    have hl : u p ≤ u (x, (‖v‖⁻¹ : ℝ) • v) := hmin (hunit x hx v hv)
    have hu : u (x, (‖v‖⁻¹ : ℝ) • v) ≤ u q := hmax (hunit x hx v hv)
    have he : u (x, (‖v‖⁻¹ : ℝ) • v) = ‖J x v‖ / ‖v‖ := by
      simp [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), div_eq_inv_mul]
    rw [he] at hl hu
    exact ⟨(le_div_iff₀ (norm_pos_iff.mpr hv)).mp hl, (div_le_iff₀ (norm_pos_iff.mpr hv)).mp hu⟩
  · refine ⟨1, 1, one_pos, one_pos, fun x hx v => ?_⟩
    have hv : v = 0 := by
      by_contra h
      exact hne ⟨_, hunit x hx v h⟩
    simp [hv]

end OMA.S_mo_301425
#print axioms OMA.S_mo_301425.compact_stretch_bounds

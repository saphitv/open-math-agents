import Mathlib

namespace OMA.S_mo_320492
open MeasureTheory

private theorem combination_energy {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {r : ℕ} {μ : Measure X}
    (φ : Fin r → X → F) (hp : ∀ i, MemLp (φ i) 2 μ) (c : Fin r → ℝ) :
    (∫ x, ‖∑ i, c i • φ i x‖^2 ∂μ) =
      ‖Fintype.linearCombination ℝ (fun i => (hp i).toLp (φ i)) c‖^2 := by
  let v := fun i => (hp i).toLp (φ i)
  let f := ∑ i, c i • v i
  have hterm (i : Fin r) : ⇑(c i • v i) =ᵐ[μ] (fun x => c i • φ i x) := by
    filter_upwards [Lp.coeFn_smul (c i) (v i), (hp i).coeFn_toLp] with x hx hy
    exact hx.trans (congrArg (fun y : F => c i • y) hy)
  have hsum : ⇑f =ᵐ[μ] (fun x => ∑ i, c i • φ i x) := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => c i • v i), ae_all_iff.2 hterm] with x hx hy
    exact hx.trans (Finset.sum_congr rfl (fun i _ => hy i))
  change _ = ‖f‖^2
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hsum] with x hx
  simp only [real_inner_self_eq_norm_sq, hx]

theorem dictionary_energy {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {r : ℕ} {μ : Measure X}
    (φ : Fin r → X → ℝ) (ψ : Fin r → X → F)
    (hp : ∀ i, MemLp (φ i) 2 μ) (hq : ∀ i, MemLp (ψ i) 2 μ)
    (hi : LinearIndependent ℝ (fun i => (hp i).toLp (φ i))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c : Fin r → ℝ,
      (∫ x, ‖∑ i, c i • ψ i x‖^2 ∂μ) ≤ K * (∫ x, (∑ i, c i * φ i x)^2 ∂μ) := by
  let A := Fintype.linearCombination ℝ (fun i => (hp i).toLp (φ i))
  let B := (Fintype.linearCombination ℝ (fun i => (hq i).toLp (ψ i))).toContinuousLinearMap
  obtain ⟨D, _, hD⟩ := A.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hi.fintypeLinearCombination_injective)
  refine ⟨(‖B‖ * (D:ℝ))^2, sq_nonneg _, fun c => ?_⟩
  have hlow : ‖c‖ ≤ (D : ℝ) * ‖A c‖ := by
    simpa [dist_zero_right] using hD.le_mul_dist c 0
  have hbound : ‖B c‖ ≤ (‖B‖ * (D:ℝ)) * ‖A c‖ := by
    calc
      _ ≤ ‖B‖ * ‖c‖ := B.le_opNorm c
      _ ≤ ‖B‖ * ((D:ℝ) * ‖A c‖) := mul_le_mul_of_nonneg_left hlow B.opNorm_nonneg
      _ = _ := (mul_assoc _ _ _).symm
  rw [combination_energy ψ hq c]
  have hφ := combination_energy φ hp c
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs] at hφ
  rw [hφ, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hbound 2

end OMA.S_mo_320492
#print axioms OMA.S_mo_320492.dictionary_energy

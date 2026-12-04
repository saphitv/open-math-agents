import Mathlib

/-! Size of the primitive finite Gauss sum that enters rank-one local factors. -/

open scoped ComplexConjugate
open ZMod
namespace LocalGauss

theorem norm_sq {N : ℕ} [NeZero N] (D : DirichletCharacter ℂ N) (h : D.IsPrimitive) :
    ‖gaussSum D stdAddChar‖^2 = N := by
  let τ := gaussSum D stdAddChar
  have e (k : ZMod N) : conj (stdAddChar (-k)) = stdAddChar k := by
    have hn : ‖stdAddChar k‖ = 1 := Circle.norm_coe _
    rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj hn, Complex.conj_conj]
  have starSum : ∑ k : ZMod N, stdAddChar k * D⁻¹ (-k) = conj τ := by
    unfold τ gaussSum
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.neg _) _ _ ?_
    intro k
    simp only [Equiv.neg_apply,map_mul,e,mul_comm]
    rw [← D.star_apply',Complex.star_def]
  have inversion := congrFun (ZMod.dft.symm_apply_apply (D : ZMod N → ℂ)) 1
  rw [ZMod.invDFT_apply] at inversion
  simp only [mul_one,smul_eq_mul,h.fourierTransform_eq_inv_mul_gaussSum,
    ← mul_assoc,← Finset.sum_mul,starSum,map_one] at inversion
  rw [mul_assoc] at inversion
  change (N : ℂ)⁻¹ * (conj τ * τ) = 1 at inversion
  have val : τ * conj τ = (N : ℂ) := by
    rw [mul_comm]
    exact (inv_mul_eq_iff_eq_mul₀ (NeZero.ne (N : ℂ))).mp inversion |>.trans (mul_one _)
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at val
  exact_mod_cast val

theorem normalized {N : ℕ} [NeZero N] (D : DirichletCharacter ℂ N) (h : D.IsPrimitive) :
    ‖gaussSum D stdAddChar / (Real.sqrt N : ℂ)‖ = 1 := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have eqn : ‖gaussSum D stdAddChar‖ = Real.sqrt N := by
    rw [← Real.sqrt_sq (norm_nonneg _),norm_sq D h]
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),eqn]
  exact div_self (Real.sqrt_pos.mpr hn).ne'

#print axioms normalized
end LocalGauss

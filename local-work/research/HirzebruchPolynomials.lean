import Mathlib

/-! Hirzebruch's multiplicative sequence, expressed in the Pontryagin classes. -/
namespace NovikovPolynomial

/-- Coefficient of t^k in sqrt(t) / tanh(sqrt(t)). -/
def rootCoeff (k : ℕ) : ℚ :=
  (2 : ℚ) ^ (2 * k) * bernoulli (2 * k) / (2 * k).factorial

open PowerSeries in
noncomputable def characteristic : PowerSeries ℚ :=
  rescale (2 : ℚ) (bernoulliPowerSeries ℚ) + X

open PowerSeries in
theorem characteristic_identity : characteristic * (rescale (2 : ℚ) (exp ℚ) - 1) =
    X * (rescale (2 : ℚ) (exp ℚ) + 1) := by
  have h := congrArg (rescale (2 : ℚ)) (bernoulliPowerSeries_mul_exp_sub_one ℚ)
  simp only [map_mul, map_sub, map_one, rescale_X, map_ofNat] at h
  rw [characteristic, add_mul, h]
  ring

open PowerSeries in
theorem coeff_even (k : ℕ) : coeff (2*k) characteristic = rootCoeff k := by
  have hn : 2*k ≠ 1 := by omega
  simp [rootCoeff, characteristic, coeff_X, hn, bernoulliPowerSeries, coeff_rescale]
  ring

open PowerSeries in
theorem coeff_odd (k : ℕ) : coeff (2*k+1) characteristic = 0 := by
  cases k with
  | zero => norm_num [characteristic, coeff_rescale, coeff_X, bernoulliPowerSeries, bernoulli_one]
  | succ k =>
    have ho : Odd (2*(k+1)+1) := ⟨k+1, rfl⟩
    have hg : 1 < 2*(k+1)+1 := by omega
    simp [characteristic, coeff_rescale, coeff_X, bernoulliPowerSeries,
      bernoulli_eq_zero_of_odd ho hg]

/-- Coefficients of t Q'(t) / Q(t), computed by coefficient comparison. -/
def logCoeff : ℕ → ℚ
  | 0 => 0
  | n+1 => (n+1 : ℚ) * rootCoeff (n+1) -
      ∑ i : Fin n, logCoeff (n-i.val) * rootCoeff (i.val+1)
termination_by k => k
decreasing_by omega

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- Newton's identities express each positive power sum in the elementary symmetric classes. -/
def powerSum (p : ℕ → A) : ℕ → A
  | 0 => 0
  | n+1 => (-1 : A)^n * (n+1 : A) * p (n+1) +
      ∑ i : Fin n, (-1 : A)^i.val * p (i.val+1) * powerSum p (n-i.val)
termination_by k => k
decreasing_by omega

/-- L_k in cohomological degree 4k, evaluated on a list of classes p_1,p_2,... . -/
def lClass (p : ℕ → A) : ℕ → A
  | 0 => 1
  | n+1 => ((n+1 : ℚ)⁻¹) • ∑ i : Fin (n+1),
      logCoeff (i.val+1) • (powerSum p (i.val+1) * lClass p (n-i.val))
termination_by k => k
decreasing_by omega

private theorem b1 : logCoeff 1 = 1/3 := by decide +kernel
private theorem b2 : logCoeff 2 = -7/45 := by decide +kernel
private theorem b3 : logCoeff 3 = 62/945 := by decide +kernel

omit [Algebra ℚ A] in
private theorem ps1 (p : ℕ → A) : powerSum p 1 = p 1 := by
  rw [powerSum]
  simp

omit [Algebra ℚ A] in
private theorem ps2 (p : ℕ → A) : powerSum p 2 = p 1 ^ 2 - 2 * p 2 := by
  rw [powerSum, Fin.sum_univ_one]
  norm_num [ps1]
  ring

omit [Algebra ℚ A] in
private theorem ps3 (p : ℕ → A) : powerSum p 3 = p 1 ^ 3 - 3 * p 1 * p 2 + 3 * p 3 := by
  rw [powerSum, Fin.sum_univ_two]
  norm_num [ps1, ps2]
  ring

theorem low_degrees (p : ℕ → A) :
    lClass p 1 = (1/3 : ℚ) • p 1 ∧
    lClass p 2 = (1/45 : ℚ) • (7 * p 2 - p 1 ^ 2) ∧
    lClass p 3 = (1/945 : ℚ) • (62 * p 3 - 13 * p 1 * p 2 + 2 * p 1 ^ 3) := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [lClass, Fin.sum_univ_succ, ps1, ps2, ps3, b1, b2, b3, Algebra.smul_def]
  <;> algebra

open MvPolynomial

/-- Degree k part of the product of the truncated characteristic series over r formal roots. -/
noncomputable def rootPolynomial (r k : ℕ) : MvPolynomial (Fin r) ℚ :=
  homogeneousComponent k (∏ i : Fin r, ∑ j ∈ Finset.range (k+1), C (rootCoeff j) * X i ^ j)

theorem symmetric_rootPolynomial (r k : ℕ) : (rootPolynomial r k).IsSymmetric := by
  intro e
  simp only [rootPolynomial, rename_homogeneousComponent, map_prod, map_sum, map_mul,
    map_pow, rename_C, rename_X]
  congr 1
  exact Equiv.prod_comp e (fun i => ∑ j ∈ Finset.range (k+1), C (rootCoeff j) * X i ^ j)

/-- L_k in the elementary symmetric Pontryagin classes p_1,...,p_r. -/
noncomputable def universalL (r k : ℕ) : MvPolynomial (Fin r) ℚ :=
  (esymmAlgEquiv (Fin r) ℚ (Fintype.card_fin r)).symm
    ⟨rootPolynomial r k, symmetric_rootPolynomial r k⟩

theorem universalL_in_roots (r k : ℕ) :
    aeval (fun i : Fin r => esymm (Fin r) ℚ (i.val+1)) (universalL r k) = rootPolynomial r k := by
  rw [← esymmAlgHom_apply]
  exact congrArg Subtype.val ((esymmAlgEquiv (Fin r) ℚ (Fintype.card_fin r)).apply_symm_apply _)

#print axioms characteristic_identity
#print axioms coeff_even
#print axioms coeff_odd
#print axioms universalL_in_roots
#print axioms low_degrees
end NovikovPolynomial

import Mathlib

namespace HookCongruence

open Finset Polynomial

/-- One plus the number of cells to the right and below a cell. -/
def hook (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  (μ.rowLen c.1 - (c.2 + 1)) + (μ.colLen c.2 - (c.1 + 1)) + 1

def numerator (μ : YoungDiagram) : ℤ :=
  ∏ c ∈ μ.cells, ((hook μ c : ℤ) ^ 2 - 25)

def denominator (μ : YoungDiagram) : ℤ :=
  ∏ c ∈ μ.cells, (hook μ c : ℤ) ^ 2

def weight (μ : YoungDiagram) : ℚ :=
  ∏ c ∈ μ.cells, (1 - 25 / (hook μ c : ℚ) ^ 2)

/-- Clear denominators in the contribution of a single Young diagram to the hook sum. -/
theorem weight_mul_denominator (μ : YoungDiagram) :
    weight μ * (denominator μ : ℚ) = (numerator μ : ℚ) := by
  unfold weight denominator numerator
  push_cast
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro c _
  have h : (hook μ c : ℚ) ≠ 0 := by
    have hn : hook μ c ≠ 0 := Nat.succ_ne_zero _
    exact_mod_cast hn
  field_simp

theorem numerator_eq_denominator_mod25 (μ : YoungDiagram) :
    (numerator μ : ZMod 25) = (denominator μ : ZMod 25) := by
  unfold numerator denominator
  push_cast
  apply Finset.prod_congr rfl
  intro c _
  rw [show (25 : ZMod 25) = 0 by decide, sub_zero]

theorem denominator_isUnit_mod25 (μ : YoungDiagram)
    (h : ∀ c ∈ μ.cells, (hook μ c).Coprime 25) : IsUnit (denominator μ : ZMod 25) := by
  unfold denominator
  push_cast
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one ?_
  intro c hc
  exact ((ZMod.isUnit_iff_coprime _ _).mpr (h c hc)).pow 2

theorem reduced_weight_mod25 (μ : YoungDiagram)
    (h : ∀ c ∈ μ.cells, (hook μ c).Coprime 25) :
    (numerator μ : ZMod 25) * (denominator μ : ZMod 25)⁻¹ = 1 := by
  rw [numerator_eq_denominator_mod25]
  exact ZMod.mul_inv_of_unit _ (denominator_isUnit_mod25 μ h)

/-- Frobenius identity for the finite Euler product used in the tau specialization. -/
theorem euler_pow_twenty_four_mod5 (N : ℕ) :
    (∏ k ∈ range N, (1 - (X : (ZMod 5)[X]) ^ (k + 1))) ^ 24 *
      (∏ k ∈ range N, (1 - (X : (ZMod 5)[X]) ^ (k + 1))) =
      ∏ k ∈ range N, (1 - (X : (ZMod 5)[X]) ^ (25 * (k + 1))) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [← pow_succ, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro k _
  change (1 - (X : (ZMod 5)[X]) ^ (k + 1)) ^ (5 ^ 2) = _
  rw [sub_pow_char_pow, one_pow, ← pow_mul, mul_comm (k + 1)]
  rfl

/-- The Euler product times its 24th power has constant term one and no terms in degrees 1–24. -/
theorem low_coeffs_mod5 (N d : ℕ) (hd : d < 25) :
    (((∏ k ∈ range N, (1 - (X : (ZMod 5)[X]) ^ (k + 1))) ^ 24 *
      (∏ k ∈ range N, (1 - (X : (ZMod 5)[X]) ^ (k + 1))))).coeff d =
        (1 : (ZMod 5)[X]).coeff d := by
  rw [euler_pow_twenty_four_mod5]
  have hdvd : (X : (ZMod 5)[X]) ^ 25 ∣
      (∏ k ∈ range N, (1 - (X : (ZMod 5)[X]) ^ (25 * (k + 1)))) - 1 := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ]
      set P : (ZMod 5)[X] := ∏ k ∈ range N, (1 - X ^ (25 * (k + 1)))
      let Q : (ZMod 5)[X] := X ^ (25 * (N + 1))
      have hQ : (X : (ZMod 5)[X]) ^ 25 ∣ Q := pow_dvd_pow _ (by omega)
      change (X : (ZMod 5)[X]) ^ 25 ∣ P * (1 - Q) - 1
      rw [show P * (1 - Q) - 1 = (P - 1) * (1 - Q) - Q by ring]
      exact dvd_sub (dvd_mul_of_dvd_left ih _) hQ
  have hz := Polynomial.X_pow_dvd_iff.mp hdvd d hd
  exact sub_eq_zero.mp (by simpa only [Polynomial.coeff_sub] using hz)

#print axioms low_coeffs_mod5
#print axioms weight_mul_denominator
#print axioms reduced_weight_mod25
#print axioms euler_pow_twenty_four_mod5

end HookCongruence

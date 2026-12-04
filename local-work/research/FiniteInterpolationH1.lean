import OMAReductions.R_Erdos1152_erdos_1152_R1

/-!
# Finite tests for divergence in Erdős problem 1152

A divided difference bounds the error on each finite test. If a sequence of
interpolants converged on a set of positive measure, Egorov’s theorem and
inner regularity would give uniform convergence on a compact subset of
positive measure, contradicting sufficiently late tests there.
-/

-- Credit: @saphitv

namespace OMA.R_Erdos1152_erdos_1152_R1_H2_R1

open Polynomial Filter MeasureTheory Finset
open scoped Topology Classical

/-- On a test set of size at least two more than the degree, the highest
divided difference annihilates the polynomial. Only points outside the
prescribed nodes can contribute to the error bound. -/
def H1 : Prop :=
  ∀ (s t : Finset ℝ), s ⊆ t → ∀ (f : ℝ → ℝ) (p : ℝ[X]),
    p.natDegree < t.card - 1 → (∀ x ∈ s, p.eval x = f x) →
    ∀ e : ℝ, (∀ x ∈ t \ s, |f x - p.eval x| ≤ e) →
      let w (x : ℝ) := (∏ y ∈ t.erase x, (x - y))⁻¹
      |∑ x ∈ t, f x * w x| ≤ e * ∑ x ∈ t \ s, |w x|

theorem finite_test_bound : H1 := by
  classical
  intro s t hst f p hd hp e he
  let w (x : ℝ) := (∏ y ∈ t.erase x, (x - y))⁻¹
  change |∑ x ∈ t, f x * w x| ≤ e * ∑ x ∈ t \ s, |w x|
  have hdeg : p.degree < t.card :=
    p.degree_le_natDegree.trans_lt (by exact_mod_cast (show p.natDegree < t.card by omega))
  have hc := Lagrange.coeff_eq_sum (s := t) (v := id) Function.injective_id.injOn hdeg
  have hz : ∑ x ∈ t, p.eval x * w x = 0 := by
    simpa only [id_eq, div_eq_mul_inv, coeff_eq_zero_of_natDegree_lt hd] using hc.symm
  have hnodes : ∑ x ∈ s, (f x - p.eval x) * w x = 0 :=
    sum_eq_zero fun x hx => by rw [hp x hx, sub_self, zero_mul]
  have herr : ∑ x ∈ t, (f x - p.eval x) * w x = ∑ x ∈ t, f x * w x := by
    simp_rw [sub_mul, sum_sub_distrib, hz, sub_zero]
  rw [← herr, ← sum_sdiff hst, hnodes, add_zero, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (he x hx) (abs_nonneg _)

#print axioms finite_test_bound
end OMA.R_Erdos1152_erdos_1152_R1_H2_R1

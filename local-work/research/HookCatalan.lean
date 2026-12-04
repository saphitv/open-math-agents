import Mathlib

namespace OMA.HookCatalan

/-- The hook count with size n+1, indexed by the leg length. A standard hook
tableau corresponds to a choice of which n labels below the corner are in the leg. -/
def hookCount (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n+1), (n.choose k)^2

lemma hooks_eq_catalan (n : ℕ) : hookCount n = (n+1) * catalan n := by
  rw [hookCount, Nat.sum_range_choose_sq, succ_mul_catalan_eq_centralBinom, Nat.centralBinom]

noncomputable def catalanTail (n : ℕ) : ℝ := (catalan n : ℝ) / n.factorial

noncomputable def hookTail : ℕ → ℝ
  | 0 => 1
  | n+1 => (hookCount n : ℝ) / (n+1).factorial

lemma hook_tail_succ (n : ℕ) : hookTail (n+1) = catalanTail n := by
  simp only [hookTail, hooks_eq_catalan, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, catalanTail]
  field_simp

lemma catalan_tail_summable : Summable catalanTail := by
  apply Summable.of_nonneg_of_le (f := fun n : ℕ => (4 : ℝ)^n / n.factorial)
  · intro n
    unfold catalanTail
    positivity
  · intro n
    unfold catalanTail
    rw [catalan_eq_centralBinom_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (Nat.div_le_self _ _ : n.centralBinom / (n+1) ≤ n.centralBinom).trans
      (Nat.centralBinom_le_four_pow n)
  · exact Real.summable_pow_div_factorial 4

/-- The expectation series differ by exactly the initial unit term. -/
lemma sum_hook_tail :
    ∑' n, hookTail n = 1 + ∑' n, catalanTail n := by
  have s : Summable hookTail := by
    apply (summable_nat_add_iff 1).1
    simpa only [hook_tail_succ] using catalan_tail_summable
  rw [← s.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  simp_rw [hook_tail_succ]
  rfl

end OMA.HookCatalan
#print axioms OMA.HookCatalan.hook_tail_succ
#print axioms OMA.HookCatalan.sum_hook_tail

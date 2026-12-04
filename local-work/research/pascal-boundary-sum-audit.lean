import OMAReductions.R_mo_514243_R1

namespace OMA.PascalBoundarySum

/-- Adjacent binomial coefficients grow by at least a factor of five thirds
through the left three eighths of the row. -/
private theorem choose_step_ratio {N k : ℕ} (hk : 8 * k + 5 ≤ 3 * N) :
    5 * N.choose k ≤ 3 * N.choose (k + 1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
  calc
    (5 * N.choose k) * (k + 1) = (5 * (k + 1)) * N.choose k := by ring
    _ ≤ (3 * (N - k)) * N.choose k := Nat.mul_le_mul_right _ (by omega)
    _ = 3 * (N.choose k * (N - k)) := by ring
    _ = 3 * (N.choose (k + 1) * (k + 1)) := by rw [Nat.choose_succ_right_eq]
    _ = (3 * N.choose (k + 1)) * (k + 1) := by ring

/-- The sum strictly before the cutoff is at most three halves of the
coefficient at the cutoff. -/
theorem left_prefix_bound {N k : ℕ} (hk : 8 * k + 5 ≤ 3 * N) :
    2 * (∑ j ∈ Finset.range k, N.choose j) ≤ 3 * N.choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hprev := ih (by omega)
    have hstep := choose_step_ratio (N := N) (k := k) (by omega)
    omega

/-- An arithmetic restriction on the cutoff in the exact H2 premise. -/
theorem index_above_three_eighths {R a : ℕ} (hR : 3 ≤ R)
    (hs : ((R - 1).choose (a + 1) : ℤ) + R - 1 ≤
      ∑ s ∈ Finset.range (a - 1 + 1), ((R - 1).choose s : ℤ)) :
    3 * (R - 1) < 8 * a + 5 := by
  by_contra! h
  by_cases ha : a = 0
  · subst a
    simp only [Nat.zero_sub, Nat.zero_add, Finset.sum_range_one,
      Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one] at hs
    have hR' : (3 : ℤ) ≤ R := by exact_mod_cast hR
    have hn : (0 : ℤ) ≤ ((R - 1 : ℕ) : ℤ) := by positivity
    linarith
  have ha' : a - 1 + 1 = a := by omega
  rw [ha'] at hs
  have hprefix := left_prefix_bound (N := R - 1) (k := a) h
  have hstep := choose_step_ratio (N := R - 1) (k := a) h
  have hle : (∑ j ∈ Finset.range a, (R - 1).choose j) ≤
      (R - 1).choose (a + 1) := by omega
  have hle' : (∑ j ∈ Finset.range a, ((R - 1).choose j : ℤ)) ≤
      ((R - 1).choose (a + 1) : ℤ) := by exact_mod_cast hle
  have hR' : (3 : ℤ) ≤ R := by exact_mod_cast hR
  linarith

end OMA.PascalBoundarySum
#print axioms OMA.PascalBoundarySum.left_prefix_bound
#print axioms OMA.PascalBoundarySum.index_above_three_eighths

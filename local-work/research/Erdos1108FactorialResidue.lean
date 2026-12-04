import FormalConjectures.ErdosProblems.«1108»

open scoped BigOperators

namespace OMA.Erdos1108Partial

/-- Modulo `k!`, only the selected positive factorials below `k` can contribute. -/
theorem factorial_sum_prefix {a : ℕ} (ha : a ∈ Erdos1108.FactorialSums) (k : ℕ) :
    ∃ T : Finset ℕ, T ⊆ (Finset.range k).erase 0 ∧
      a % k.factorial = (∑ n ∈ T, n.factorial) % k.factorial := by
  rcases ha with ⟨S, hpos, rfl⟩
  refine ⟨S.filter (· < k), ?_, ?_⟩
  · intro n hn
    obtain ⟨hnS, hnk⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_erase.mpr ⟨(hpos n hnS).ne', Finset.mem_range.mpr hnk⟩
  · have hsplit := Finset.sum_filter_add_sum_filter_not S (fun n => n < k) Nat.factorial
    rw [← hsplit, Nat.add_mod]
    have hdvd : k.factorial ∣ ∑ n ∈ S.filter (fun n => ¬ n < k), n.factorial :=
      Finset.dvd_sum fun n hn =>
        Nat.factorial_dvd_factorial (Nat.le_of_not_gt (Finset.mem_filter.mp hn).2)
    rw [Nat.mod_eq_zero_of_dvd hdvd, Nat.add_zero, Nat.mod_mod]

end OMA.Erdos1108Partial

#print axioms OMA.Erdos1108Partial.factorial_sum_prefix

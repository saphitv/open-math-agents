import Mathlib

namespace BoxTradeCounts

def hits {n : ℕ} (i : Fin n) (w : List (Fin n × Fin n)) : ℕ :=
  w.countP (fun p => decide (p.1 = i ∨ p.2 = i))

theorem sum_hits_le {n : ℕ} (w : List (Fin n × Fin n)) (S : Finset (Fin n))
    (hi : ∀ p ∈ w, ¬ (p.1 ∈ S ∧ p.2 ∈ S)) :
    (∑ i ∈ S, hits i w) ≤ w.length := by
  induction w with
  | nil => simp [hits]
  | cons p w ih =>
    have ht := ih (fun q hq => hi q (List.mem_cons_of_mem _ hq))
    have hp := hi p List.mem_cons_self
    obtain ⟨k, hk⟩ : ∃ k : Fin n, ∀ i ∈ S, p.1 = i ∨ p.2 = i → k = i := by
      by_cases h : p.1 ∈ S
      · refine ⟨p.1, ?_⟩
        rintro i hi (e | rfl)
        · exact e
        · exact (hp ⟨h, hi⟩).elim
      · refine ⟨p.2, ?_⟩
        rintro i hi (rfl | e)
        · exact (h hi).elim
        · exact e
    calc
      (∑ i ∈ S, hits i (p :: w)) ≤ ∑ i ∈ S, (hits i w + if k = i then 1 else 0) := by
        apply Finset.sum_le_sum
        intro i his
        by_cases e : p.1 = i ∨ p.2 = i
        · simp [hits, e, hk i his e]
        · simp [hits, e]
      _ = (∑ i ∈ S, hits i w) + (if k ∈ S then 1 else 0) := by
        simp [Finset.sum_add_distrib]
      _ ≤ (p :: w).length := by
        simp only [List.length_cons]
        split <;> omega

end BoxTradeCounts

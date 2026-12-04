import Mathlib

namespace BSD5077

variable {G : Type*} [AddCommGroup G]

/-- A relation whose coefficients must all be even can be repeatedly divided by two. -/
private theorem zero_of_even_relations (A B C : G)
    (ht : ∀ Q : G, (2 : ℤ) • Q = 0 → Q = 0)
    (heven : ∀ a b c : ℤ, a • A + b • B + c • C = 0 → 2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c)
    (a b c : ℤ) (h : a • A + b • B + c • C = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  induction hsize : a.natAbs + b.natAbs + c.natAbs using Nat.strong_induction_on
      generalizing a b c with
  | h n ih =>
    by_cases hz : a = 0 ∧ b = 0 ∧ c = 0
    · exact hz
    obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩, ⟨k, rfl⟩⟩ := heven a b c h
    have hhalf : i • A + j • B + k • C = 0 := by
      apply ht
      simpa only [smul_add, mul_smul] using h
    have hlt : i.natAbs + j.natAbs + k.natAbs < n := by
      rw [← hsize]
      simp only [Int.natAbs_mul]
      change _ < 2 * _ + 2 * _ + 2 * _
      have hn : ¬(i.natAbs = 0 ∧ j.natAbs = 0 ∧ k.natAbs = 0) := by
        simpa using hz
      omega
    obtain ⟨hi, hj, hk⟩ := ih _ hlt i j k hhalf rfl
    simp [hi, hj, hk]

/-- With trivial 2-torsion, independence modulo doubling implies integer independence. -/
theorem independent_of_parity (A B C : G)
    (ht : ∀ Q : G, (2 : ℤ) • Q = 0 → Q = 0)
    (hA : ∀ Q : G, (2 : ℕ) • Q ≠ A)
    (hB : ∀ Q : G, (2 : ℕ) • Q ≠ B)
    (hC : ∀ Q : G, (2 : ℕ) • Q ≠ C)
    (hAB : ∀ Q : G, (2 : ℕ) • Q ≠ A + B)
    (hAC : ∀ Q : G, (2 : ℕ) • Q ≠ A + C)
    (hBC : ∀ Q : G, (2 : ℕ) • Q ≠ B + C)
    (hABC : ∀ Q : G, (2 : ℕ) • Q ≠ A + B + C) :
    LinearIndependent ℤ ![A, B, C] := by
  have heven (a b c : ℤ) (h : a • A + b • B + c • C = 0) :
      2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c := by
    have split (t : ℤ) (P : G) :
        t • P = (2 : ℤ) • ((t / 2) • P) + (t % 2) • P := by
      rw [← mul_smul, ← add_smul]
      congr 1
      omega
    have key : (2 : ℕ) • (-((a / 2) • A + (b / 2) • B + (c / 2) • C)) =
        (a % 2) • A + (b % 2) • B + (c % 2) • C := by
      apply eq_of_sub_eq_zero
      calc
        _ = -(a • A + b • B + c • C) := by
          rw [split a A, split b B, split c C, two_nsmul]
          simp only [two_zsmul]
          abel
        _ = 0 := by simp [h]
    have bit (t : ℤ) : t % 2 = 0 ∨ t % 2 = 1 := by omega
    rcases bit a with ha | ha <;> rcases bit b with hb | hb <;> rcases bit c with hc | hc
    all_goals simp only [ha, hb, hc, zero_smul, one_smul, zero_add, add_zero] at key
    all_goals first | omega | exact (hA _ key).elim | exact (hB _ key).elim |
      exact (hC _ key).elim | exact (hAB _ key).elim | exact (hAC _ key).elim |
      exact (hBC _ key).elim | exact (hABC _ key).elim
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  have h : g 0 • A + g 1 • B + g 2 • C = 0 := by
    simpa [Fin.sum_univ_succ, add_assoc] using hg
  obtain ⟨ha, hb, hc⟩ := zero_of_even_relations A B C ht heven _ _ _ h
  fin_cases i <;> assumption

end BSD5077

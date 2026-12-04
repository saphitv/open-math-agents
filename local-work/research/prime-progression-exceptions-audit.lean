import Mathlib

namespace OMA.PrimeProgressionExceptions

/-- The bounded difference search can enumerate ascending progressions, with
the first prime and positive step multiplier as its search parameters. -/
theorem descending_iff_ascending {p : ℕ} (hp : p.Prime) :
    (∃ t ∈ Finset.Icc 1 (p / 1470), ∀ i ∈ Finset.Icc 1 7,
      (p - i * (210 * t)).Prime) ↔
      ∃ a t : ℕ, 0 < t ∧ p = a + 1470 * t ∧ ∀ j ≤ 7, (a + j * (210 * t)).Prime := by
  constructor
  · rintro ⟨t, ht, h⟩
    have hlo := (Finset.mem_Icc.mp ht).1
    have hhi := (Finset.mem_Icc.mp ht).2
    let a := p - 1470 * t
    have ha : p = a + 1470 * t := by dsimp [a]; omega
    refine ⟨a, t, by omega, ha, fun j hj => ?_⟩
    by_cases he : j = 7
    · subst j
      rwa [show 7 * (210 * t) = 1470 * t by ring, ← ha]
    · have hprime := h (7-j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hsum : (7-j) * (210*t) + j * (210*t) = 1470*t := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hj]
        ring
      rwa [show p - (7-j) * (210*t) = a + j * (210*t) by omega] at hprime
  · rintro ⟨a, t, ht, ha, h⟩
    refine ⟨t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun i hi => ?_⟩
    obtain ⟨_, hi'⟩ := Finset.mem_Icc.mp hi
    have hsum : (7-i) * (210*t) + i * (210*t) = 1470*t := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hi']
      ring
    rw [show p - i * (210*t) = a + (7-i) * (210*t) by omega]
    exact h (7-i) (by omega)

/-- The least allowable step already requires an endpoint of at least 1472. -/
theorem endpoint_lower_bound {p : ℕ}
    (h : ∃ t ∈ Finset.Icc 1 (p / 1470), ∀ i ∈ Finset.Icc 1 7,
      (p - i * (210 * t)).Prime) : 1472 ≤ p := by
  obtain ⟨t, ht, hp⟩ := h
  have ht' := (Finset.mem_Icc.mp ht).1
  have hsmall := (hp 7 (by decide)).two_le
  omega

/-- The first endpoint reported by OEIS is witnessed by step 210. -/
theorem endpoint_1669 :
    Nat.Prime 1669 ∧ ∃ t ∈ Finset.Icc 1 (1669 / 1470), ∀ i ∈ Finset.Icc 1 7,
      (1669 - i * (210 * t)).Prime := by
  refine ⟨by norm_num, 1, by decide, ?_⟩
  intro i hi
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
  interval_cases i <;> norm_num

end OMA.PrimeProgressionExceptions
#print axioms OMA.PrimeProgressionExceptions.descending_iff_ascending
#print axioms OMA.PrimeProgressionExceptions.endpoint_lower_bound
#print axioms OMA.PrimeProgressionExceptions.endpoint_1669

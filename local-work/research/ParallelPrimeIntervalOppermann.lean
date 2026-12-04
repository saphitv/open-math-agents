import OMAReductions.R_oeis_a127441_R1

/-! The short-interval hypothesis implies both halves of Oppermann's conjecture. -/

namespace OMA.PrimeIntervalConsequences

private theorem prime_below {n m : ℕ} (h : OMA.R_oeis_a127441_R1.H2)
    (hn : 116 < n) (hm : n < (m+1)^2) : ∃ p, p.Prime ∧ n < p ∧ p ≤ n+m := by
  obtain ⟨p,hp,hgt,hsq⟩ := h n hn
  refine ⟨p,hp,hgt,?_⟩
  by_contra! hnp
  have hdist : m+1 ≤ p-n := by omega
  exact (Nat.not_le_of_gt hm) ((Nat.pow_le_pow_left hdist 2).trans hsq)

/-- For m at least eleven, H2 implies there is a prime on each side of m²+m. -/
theorem oppermann_above_ten (h : OMA.R_oeis_a127441_R1.H2) (m : ℕ) (hm : 11 ≤ m) :
    (∃ p, p.Prime ∧ m^2 < p ∧ p < m^2+m) ∧
    (∃ p, p.Prime ∧ m^2+m < p ∧ p < (m+1)^2) := by
  have hn : 116 < m^2 := by nlinarith
  have hgt : m^2+m < (m+1)^2 := by nlinarith
  obtain ⟨p,hp,hp',hp''⟩ := prime_below h hn (show m^2 < (m+1)^2 by nlinarith)
  obtain ⟨q,hq,hq',hq''⟩ := prime_below h (show 116 < m^2+m by omega) hgt
  refine ⟨⟨p,hp,hp',lt_of_le_of_ne hp'' ?_⟩,⟨q,hq,hq',?_⟩⟩
  · intro he
    have hfac : p = m*(m+1) := by rw [he]; ring
    exact (Nat.not_prime_mul (by omega) (by omega)) (hfac ▸ hp)
  · nlinarith

/-- The short-interval hypothesis implies Oppermann's conjecture at every m > 1. -/
theorem oppermann (h : OMA.R_oeis_a127441_R1.H2) (m : ℕ) (hm : 1 < m) :
    (∃ p, p.Prime ∧ m^2 < p ∧ p < m^2+m) ∧
    (∃ p, p.Prime ∧ m^2+m < p ∧ p < (m+1)^2) := by
  by_cases hm' : 11 ≤ m
  · exact oppermann_above_ten h m hm'
  interval_cases m
  · exact ⟨⟨5,by decide,by decide,by decide⟩,⟨7,by decide,by decide,by decide⟩⟩
  · exact ⟨⟨11,by decide,by decide,by decide⟩,⟨13,by decide,by decide,by decide⟩⟩
  · exact ⟨⟨17,by decide,by decide,by decide⟩,⟨23,by decide,by decide,by decide⟩⟩
  · exact ⟨⟨29,by decide,by decide,by decide⟩,⟨31,by decide,by decide,by decide⟩⟩
  · exact ⟨⟨37,by decide,by decide,by decide⟩,⟨43,by decide,by decide,by decide⟩⟩
  · exact ⟨⟨53,by decide,by decide,by decide⟩,⟨59,by decide,by decide,by decide⟩⟩
  · exact ⟨⟨67,by decide,by decide,by decide⟩,⟨73,by decide,by decide,by decide⟩⟩
  · exact ⟨⟨83,by decide,by decide,by decide⟩,⟨97,by decide,by decide,by decide⟩⟩
  · exact ⟨⟨101,by decide,by decide,by decide⟩,⟨113,by decide,by decide,by decide⟩⟩

#print axioms oppermann
end OMA.PrimeIntervalConsequences

import Mathlib

namespace A054272

private theorem minFac_mul_primes {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p ≤ q) : Nat.minFac (p * q) = p := by
  have hdiv : p ∣ p * q := ⟨q, rfl⟩
  have hn : p * q ≠ 1 := by
    have := Nat.mul_le_mul hp.two_le hq.two_le
    omega
  refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le hdiv) ?_
  have hr := Nat.minFac_prime hn
  rcases hr.dvd_mul.mp (Nat.minFac_dvd (p * q)) with hd | hd
  · exact le_of_eq ((Nat.dvd_prime hp).mp hd |>.resolve_left hr.ne_one).symm
  · exact hpq.trans (le_of_eq ((Nat.dvd_prime hq).mp hd |>.resolve_left hr.ne_one).symm)

/-- Multiplication by `p` pairs the primes counted by A054272 with the
integers in `(p, p³)` that have smallest prime factor `p`. -/
theorem prime_count_eq_minFac_count {p : ℕ} (hp : Nat.Prime p) :
    ((Finset.Icc p (p ^ 2)).filter Nat.Prime).card =
      ((Finset.Ioo p (p ^ 3)).filter (fun m => m.minFac = p)).card := by
  refine Finset.card_bij (fun q _ => p * q) ?_ ?_ ?_
  · intro q hq
    obtain ⟨⟨hpq, hqle⟩, hprime⟩ := Finset.mem_filter.mp hq
      |>.imp_left Finset.mem_Icc.mp
    have hqlt : q < p ^ 2 := by
      refine lt_of_le_of_ne hqle ?_
      intro heq
      exact (Nat.Prime.not_prime_pow (by decide : 2 ≤ 2)) (heq ▸ hprime)
    have hlower : p < p * q := by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hprime.one_lt hp.pos
    have hupper : p * q < p ^ 3 := by
      simpa only [pow_succ', show 3 = 2 + 1 by rfl] using
        Nat.mul_lt_mul_of_pos_left hqlt hp.pos
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Ioo.mpr ⟨hlower, hupper⟩, minFac_mul_primes hp hprime hpq⟩
  · intro q _ r _ heq
    exact Nat.eq_of_mul_eq_mul_left hp.pos heq
  · intro m hm
    obtain ⟨⟨hpm, hmcube⟩, hmin⟩ := Finset.mem_filter.mp hm
      |>.imp_left Finset.mem_Ioo.mp
    have hdvd : p ∣ m := hmin ▸ Nat.minFac_dvd m
    obtain ⟨q, rfl⟩ := hdvd
    have hqpos : 0 < q := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hpm
    have hqone : q ≠ 1 := by
      rintro rfl
      simp at hpm
    have hpqmin : p ≤ q.minFac := by
      rw [← hmin]
      exact Nat.minFac_le_of_dvd (Nat.minFac_prime hqone).two_le
        ((Nat.minFac_dvd q).trans ⟨p, Nat.mul_comm p q⟩)
    have hqlt : q < p ^ 2 := by
      apply Nat.lt_of_mul_lt_mul_left (a := p)
      simpa only [pow_succ', show 3 = 2 + 1 by rfl] using hmcube
    have hprime : Nat.Prime q := by
      by_contra hn
      have hsq : p ^ 2 ≤ q :=
        (Nat.pow_le_pow_left hpqmin 2).trans (Nat.minFac_sq_le_self hqpos hn)
      exact (not_le_of_gt hqlt) hsq
    have hpq : p ≤ q := hpqmin.trans (Nat.minFac_le hqpos)
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpq, hqlt.le⟩, hprime⟩, rfl⟩

/-- Including the two endpoints gives the OEIS identity A250474 = A054272 + 2. -/
theorem prime_count_add_two_eq_minFac_count {p : ℕ} (hp : Nat.Prime p) :
    ((Finset.Icc p (p ^ 2)).filter Nat.Prime).card + 2 =
      ((Finset.Icc 1 (p ^ 3)).filter (fun m => m.minFac = p)).card := by
  let interior := (Finset.Ioo p (p ^ 3)).filter (fun m => m.minFac = p)
  have hp_lt_cube : p < p ^ 3 := by
    simpa only [pow_one] using Nat.pow_lt_pow_right hp.one_lt (by decide : 1 < 3)
  have hcube : (p ^ 3).minFac = p := by
    have hne : p ^ 3 ≠ 1 := ne_of_gt (hp.one_lt.trans hp_lt_cube)
    have hprime := Nat.minFac_prime hne
    exact (Nat.dvd_prime hp).mp (hprime.dvd_of_dvd_pow (Nat.minFac_dvd _))
      |>.resolve_left hprime.ne_one
  have hset :
      (Finset.Icc 1 (p ^ 3)).filter (fun m => m.minFac = p) =
        insert p (insert (p ^ 3) interior) := by
    ext m
    simp only [interior, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]
    constructor
    · rintro ⟨⟨hm_pos, hm_le⟩, hm_min⟩
      have hle : p ≤ m := hm_min ▸ Nat.minFac_le hm_pos
      rcases eq_or_lt_of_le hle with h | h
      · exact Or.inl h.symm
      · rcases eq_or_lt_of_le hm_le with heq | hlt
        · exact Or.inr (Or.inl heq)
        · exact Or.inr (Or.inr ⟨⟨h, hlt⟩, hm_min⟩)
    · rintro (rfl | rfl | ⟨⟨hm_gt, hm_lt⟩, hm_min⟩)
      · exact ⟨⟨hp.pos, hp_lt_cube.le⟩, hp.minFac_eq⟩
      · exact ⟨⟨hp.pos.trans hp_lt_cube, le_rfl⟩, hcube⟩
      · exact ⟨⟨hp.pos.trans hm_gt, hm_lt.le⟩, hm_min⟩
  have hnot_cube : p ^ 3 ∉ interior := by simp [interior]
  have hnot_p : p ∉ insert (p ^ 3) interior := by
    simp [interior, hp_lt_cube.ne]
  rw [hset, Finset.card_insert_of_notMem hnot_p, Finset.card_insert_of_notMem hnot_cube,
    prime_count_eq_minFac_count hp]

end A054272

#print axioms A054272.prime_count_eq_minFac_count
#print axioms A054272.prime_count_add_two_eq_minFac_count

import Mathlib

namespace OMA.A262880Local

open scoped Pointwise

private theorem card_le_mul_card_power_image {F : Type*} [Field F] [DecidableEq F]
    (s : Finset F) (a : F) (ha : a ≠ 0) (k : ℕ) (hk : 0 < k) :
    s.card ≤ (s.image (fun x => a*x^k)).card * k := by
  let f := fun x : F => a*x^k
  calc
    s.card = ∑ y ∈ s.image f, (s.filter (fun x => f x = y)).card :=
      Finset.card_eq_sum_card_image f s
    _ ≤ ∑ _y ∈ s.image f, k := by
      apply Finset.sum_le_sum
      intro y _
      have hcard : (Polynomial.nthRootsFinset k (a⁻¹*y)).card ≤ k := by
        rw [Polynomial.nthRootsFinset_def]
        exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
      apply (Finset.card_le_card (t := Polynomial.nthRootsFinset k (a⁻¹*y)) ?_).trans hcard
      intro x hx
      have he : a*x^k = y := (Finset.mem_filter.mp hx).2
      exact (Polynomial.mem_nthRootsFinset hk _).mpr
        (by rw [← he, ← mul_assoc, inv_mul_cancel₀ ha, one_mul])
    _ = (s.image f).card * k := by simp [mul_comm]

private theorem field_seed_large {p b : ℕ} [Fact p.Prime] (hp : p.Prime)
    (hl : 15 ≤ p) (hb : 1 ≤ b) (hb' : b ≤ 4) (r : ZMod p) :
    ∃ u x y : ZMod p, u ≠ 0 ∧ u^2 + 8*(x^3+(b : ZMod p)*y^3) = r := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let U : Finset (ZMod p) := Finset.univ
  let S := (U.erase 0).image (fun u => 1*u^2)
  let C := U.image (fun x => 8*x^3)
  let D := U.image (fun y => (8*(b : ZMod p))*y^3)
  have hpU : U.card = p := by simp [U, ZMod.card]
  have h8 : (8 : ZMod p) ≠ 0 := by
    change ((8 : ℕ) : ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h => (by omega : ¬ p ≤ 8) (Nat.le_of_dvd (by decide) h)
  have hb₀ : (b : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h => (by omega : ¬ p ≤ b) (Nat.le_of_dvd (by omega) h)
  have hS : p - 1 ≤ S.card * 2 := by
    simpa only [Finset.card_erase_of_mem (by simp [U] : (0 : ZMod p) ∈ U), hpU] using
      card_le_mul_card_power_image (U.erase 0) 1 one_ne_zero 2 (by decide)
  have hC : p ≤ C.card * 3 := by
    simpa only [hpU] using card_le_mul_card_power_image U 8 h8 3 (by decide)
  have hD : p ≤ D.card * 3 := by
    simpa only [hpU] using
      card_le_mul_card_power_image U (8*(b : ZMod p)) (mul_ne_zero h8 hb₀) 3 (by decide)
  have s₀ : S.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_erase.mpr
    ⟨one_ne_zero, by simp [U]⟩)⟩
  have c₀ : C.Nonempty := ⟨_, Finset.mem_image_of_mem _ (show (0 : ZMod p) ∈ U by simp [U])⟩
  have d₀ : D.Nonempty := ⟨_, Finset.mem_image_of_mem _ (show (0 : ZMod p) ∈ U by simp [U])⟩
  have hsc := ZMod.cauchy_davenport hp s₀ c₀
  have hscd := ZMod.cauchy_davenport hp (s₀.add c₀) d₀
  have hfull : (S + C + D).card ≥ p := by omega
  have heq : S + C + D = U := Finset.eq_of_subset_of_card_le
    (by intro a _; exact Finset.mem_univ a) (by simpa only [hpU] using hfull)
  have hr : r ∈ S + C + D := by rw [heq]; exact Finset.mem_univ _
  obtain ⟨sc, hsc', d, hd', he⟩ := Finset.mem_add.mp hr
  obtain ⟨s, hs', cc, hc', rfl⟩ := Finset.mem_add.mp hsc'
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hs'
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc'
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hd'
  exact ⟨u,x,y,(Finset.mem_erase.mp hu).1, by linear_combination he⟩

private def SmallSeed (p : ℕ) :=
  ∀ b : Fin 4, ∀ r : ZMod p, ∃ u x y : ZMod p,
    u ≠ 0 ∧ u^2+8*(x^3+((b.val + 1 : ℕ) : ZMod p)*y^3) = r

private theorem field_seed_small {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hl : p < 15) :
    SmallSeed p := by
  have he : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
    have hn := hp.two_le
    interval_cases p <;> first | contradiction | decide
  rcases he with rfl|rfl|rfl|rfl|rfl
  all_goals unfold SmallSeed
  all_goals decide +kernel

theorem odd_prime_seed (p b n : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hb : 1 ≤ b) (hb' : b ≤ 4) :
    ∃ u x y : ℕ, Nat.Coprime u p ∧
      Nat.ModEq p (u^2+8*(x^3+b*y^3)) (8*n+1) := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let r := (8*(n : ZMod p) + 1)
  have hs : ∃ u x y : ZMod p, u ≠ 0 ∧ u^2 + 8*(x^3+(b : ZMod p)*y^3) = r := by
    by_cases hl : 15 ≤ p
    · exact field_seed_large hp hl hb hb' r
    · let b' : Fin 4 := ⟨b-1, by omega⟩
      have hh : b'.val + 1 = b := by dsimp [b']; omega
      simpa only [hh] using field_seed_small hp hp2 (by omega) b' r
  obtain ⟨u,x,y,hu,h⟩ := hs
  refine ⟨u.val, x.val, y.val, ?_, ?_⟩
  · rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, ← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
    exact hu
  · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    simpa [ZMod.natCast_zmod_val, r] using h

#print axioms odd_prime_seed
end OMA.A262880Local

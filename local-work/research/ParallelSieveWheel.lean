import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# A wheel capacity bound for large-prime fibers

Inside a single residue class modulo a stride coprime to the wheel size,
the wheel residue singles out at most one point in each complete block.
For surviving primes above three, the parity constraint doubles the stride,
and the sieve modulo three leaves just two wheel residues.
-/

namespace OMA.PrimeGapWheel

open Finset

/-- Within a common stride residue, each allowed wheel residue occupies at
most one point per block of length the stride times the wheel size. -/
theorem card_le_wheel_blocks (S A : Finset ℕ) {d w y : ℕ}
    (hc : d.Coprime w) (hy : ∀ m ∈ S, m ≤ y)
    (hr : ∀ m ∈ S, ∀ n ∈ S, m ≡ n [MOD d])
    (ha : ∀ m ∈ S, m % w ∈ A) :
    S.card ≤ (y / (d * w) + 1) * A.card := by
  let f (m : ℕ) : ℕ × ℕ := (m / (d*w), m % w)
  rw [← card_range (y / (d*w) + 1), ← card_product]
  apply card_le_card_of_injOn f
  · intro m hm
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hy m hm))),
      ha m hm⟩
  · intro m hm n hn he
    have hdw := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨hr m hm n hn, congrArg Prod.snd he⟩
    have hquo : m / (d*w) = n / (d*w) := congrArg Prod.fst he
    calc
      m = m % (d*w) + (d*w) * (m / (d*w)) := (Nat.mod_add_div m (d*w)).symm
      _ = n % (d*w) + (d*w) * (n / (d*w)) := by
        rw [show m % (d*w) = n % (d*w) from hdw, hquo]
      _ = n := Nat.mod_add_div n (d*w)

/-- Sieve survivors in one class modulo a prime greater than three occur at
most twice per block of length six times that prime. -/
theorem prime_fiber_card (S : Finset ℕ) {p y a₂ a₃ : ℕ}
    (hp : p.Prime) (hp₃ : 3 < p) (hy : ∀ m ∈ S, m ≤ y)
    (hpclass : ∀ m ∈ S, ∀ n ∈ S, m ≡ n [MOD p])
    (h₂ : ∀ m ∈ S, ¬ m ≡ a₂ [MOD 2])
    (h₃ : ∀ m ∈ S, ¬ m ≡ a₃ [MOD 3]) :
    S.card ≤ 2 * (y / (6 * p) + 1) := by
  have hc₂ : Nat.Coprime 2 p :=
    (hp.odd_of_ne_two (by omega)).coprime_two_left
  have hn₃ : ¬ 3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  have hc₃ : (2*p).Coprime 3 :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr (Nat.prime_three.not_dvd_mul (by decide) hn₃)).symm
  have hp₂class (m : ℕ) (hm : m ∈ S) (n : ℕ) (hn : n ∈ S) :
      m ≡ n [MOD 2*p] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul hc₂).mp
    refine ⟨?_, hpclass m hm n hn⟩
    have hma := h₂ m hm
    have hna := h₂ n hn
    change m % 2 ≠ a₂ % 2 at hma
    change n % 2 ≠ a₂ % 2 at hna
    change m % 2 = n % 2
    omega
  let A := (range 3).erase (a₃ % 3)
  have ha (m : ℕ) (hm : m ∈ S) : m % 3 ∈ A :=
    mem_erase.mpr ⟨h₃ m hm, mem_range.mpr (Nat.mod_lt _ (by decide))⟩
  have hA : A.card = 2 := by
    unfold A
    rw [card_erase_of_mem (mem_range.mpr (Nat.mod_lt _ (by decide))), card_range]
  have h := card_le_wheel_blocks S A hc₃ hy hp₂class ha
  rwa [hA, show 2*p*3 = 6*p by omega, Nat.mul_comm _ 2] at h

/-- For the large-prime packing step, replacing parity alone with the
mod-three restriction bounds the covered count by a sum of wheel capacities. -/
theorem prime_fiber_budget (P U : Finset ℕ) (f : ℕ → ℕ) {y a₂ a₃ : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p) (hU : U.image f ⊆ P)
    (hy : ∀ m ∈ U, m ≤ y)
    (h₂ : ∀ m ∈ U, ¬ m ≡ a₂ [MOD 2])
    (h₃ : ∀ m ∈ U, ¬ m ≡ a₃ [MOD 3])
    (hf : ∀ m ∈ U, ∀ n ∈ U, f m = f n → m ≡ n [MOD f m]) :
    U.card + (P \ U.image f).card ≤
      (∑ p ∈ U.image f, 2 * (y / (6*p) + 1)) + (P \ U.image f).card := by
  apply Nat.add_le_add_right
  rw [card_eq_sum_card_fiberwise (f := f) (t := U.image f) (fun m hm => mem_image_of_mem f hm)]
  apply sum_le_sum
  intro p hp
  have hp' := hP p (hU hp)
  refine prime_fiber_card (U.filter fun m => f m = p) hp'.1 hp'.2
    (fun m hm => hy m (mem_filter.mp hm).1) ?_
    (fun m hm => h₂ m (mem_filter.mp hm).1)
    (fun m hm => h₃ m (mem_filter.mp hm).1)
  intro m hm n hn
  obtain ⟨hm, hmp⟩ := mem_filter.mp hm
  obtain ⟨hn, hnp⟩ := mem_filter.mp hn
  simpa only [hmp] using hf m hm n hn (hmp.trans hnp.symm)

/-- Distinct large-prime residue fibers cannot share two points in an
interval shorter than the product of their moduli. -/
theorem overlap_card_le_one (S : Finset ℕ) {p q y a b : ℕ}
    (hc : p.Coprime q) (h : y < p*q)
    (hy : ∀ m ∈ S, m ≤ y)
    (hp : ∀ m ∈ S, m ≡ a [MOD p]) (hq : ∀ m ∈ S, m ≡ b [MOD q]) :
    S.card ≤ 1 := by
  have hw := card_le_wheel_blocks S {b % q} hc hy
    (fun m hm n hn => (hp m hm).trans (hp n hn).symm)
    (fun m hm => mem_singleton.mpr (hq m hm))
  simpa only [card_singleton, Nat.mul_one, Nat.div_eq_of_lt h, Nat.zero_add] using hw

#print axioms card_le_wheel_blocks
#print axioms prime_fiber_card
#print axioms prime_fiber_budget
#print axioms overlap_card_le_one

end OMA.PrimeGapWheel

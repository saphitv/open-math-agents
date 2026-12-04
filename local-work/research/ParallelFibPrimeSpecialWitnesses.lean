import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! An exact classification at the parity-obstruction example in OEIS A154417. -/

namespace OMA.FibPrime

/-- The five possible triples of prime and positive indices at 932633. -/
def Profile (p s t : ℕ) : Prop :=
  (p = 516611 ∧ s = 3 ∧ t = 10) ∨
  (p = 932417 ∧ s = 12 ∧ t = 4) ∨
  (p = 516469 ∧ s = 12 ∧ t = 10) ∨
  (p = 929977 ∧ s = 18 ∧ t = 4) ∨
  (p = 863081 ∧ s = 24 ∧ t = 8)

instance (p s t : ℕ) : Decidable (Profile p s t) := by
  unfold Profile
  infer_instance

/-- Trial-divisor witnesses for the excluded pairs. -/
private def divisors : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 43, 47, 61, 71, 89, 103, 137, 173, 191, 193, 199, 269, 277, 367, 433, 461, 467, 719, 751]

private def dividesProperly (p d : ℕ) : Bool :=
  decide (2 ≤ d ∧ d < p ∧ d ∣ p)

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem profileCheck :
    ∀ (s : Fin 31) (t : Fin 11),
      let p := 932633 - (Nat.fib s.val + Nat.fib (3 * t.val) / 2)
      2 ≤ p → Odd p → 0 < s.val → 0 < t.val →
        Profile p s.val t.val ∨ divisors.any (dividesProperly p) = true := by
  decide +kernel

/-- All representations of 932633 by an odd prime and the two positive indexed summands. -/
theorem representations_932633 (p s t : ℕ) :
    (p.Prime ∧ Odd p ∧ 0 < s ∧ 0 < t ∧ p + Nat.fib s + Nat.fib (3 * t) / 2 = 932633) ↔
      Profile p s t := by
  constructor
  · rintro ⟨hp, ho, hs, ht, hsum⟩
    have hslt : s < 31 := by
      by_contra! h
      have hf := Nat.fib_mono h
      have hf' : 932633 < Nat.fib 31 := by decide +kernel
      omega
    have htlt : t < 11 := by
      by_contra! h
      have hi : 33 ≤ 3 * t := by omega
      have hf := Nat.fib_mono hi
      have hf' : 2 * 932634 ≤ Nat.fib 33 := by decide +kernel
      omega
    have hpEq : p = 932633 - (Nat.fib s + Nat.fib (3 * t) / 2) := by omega
    have htwo := hp.two_le
    rw [hpEq] at htwo ho ⊢
    rcases profileCheck ⟨s, hslt⟩ ⟨t, htlt⟩ htwo ho hs ht with h | h
    · exact h
    · obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
      have hd' : 2 ≤ d ∧ d < 932633 - (Nat.fib s + Nat.fib (3 * t) / 2) ∧
          d ∣ 932633 - (Nat.fib s + Nat.fib (3 * t) / 2) := of_decide_eq_true hd
      rw [← hpEq] at hd'
      exact ((Nat.prime_def_lt'.mp hp).2 d hd'.1 hd'.2.1 hd'.2.2).elim
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
            ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) <;> norm_num

/-- The conjectured representation exists at this value, and both summands must be even. -/
theorem both_summands_even_932633 {p s t : ℕ}
    (h : p.Prime ∧ Odd p ∧ 0 < s ∧ 0 < t ∧ p + Nat.fib s + Nat.fib (3 * t) / 2 = 932633) :
    Even (Nat.fib s) ∧ Even (Nat.fib (3 * t) / 2) := by
  rcases (representations_932633 p s t).mp h with
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals decide +kernel

#print axioms representations_932633
#print axioms both_summands_even_932633

end OMA.FibPrime

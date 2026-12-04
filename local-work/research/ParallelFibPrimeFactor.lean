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

private def factorTable : Array (Array ℕ) :=
  #[#[13, 2, 61, 2, 7, 2, 3, 2, 17, 2, 17],
    #[2, 3, 2, 5, 2, 11, 2, 3, 2, 3, 2],
    #[2, 3, 2, 5, 2, 11, 2, 3, 2, 3, 2],
    #[3, 2, 23, 2, 3, 2, 23, 2, 3, 2, 0],
    #[2, 61, 2, 3, 2, 3, 2, 7, 2, 7, 2],
    #[2, 23, 2, 29, 2, 7, 2, 5, 2, 61, 2],
    #[3, 2, 47, 2, 3, 2, 13, 2, 3, 2, 5],
    #[2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2],
    #[2, 29, 2, 3, 2, 3, 2, 61, 2, 103, 2],
    #[467, 2, 3, 2, 47, 2, 13, 2, 5, 2, 3],
    #[2, 3, 2, 7, 2, 19, 2, 3, 2, 3, 2],
    #[2, 719, 2, 47, 2, 7, 2, 461, 2, 5, 2],
    #[23, 2, 5, 2, 0, 2, 3, 2, 5, 2, 0],
    #[2, 13, 2, 193, 2, 5, 2, 29, 2, 367, 2],
    #[2, 5, 2, 7, 2, 173, 2, 11, 2, 277, 2],
    #[59, 2, 3, 2, 173, 2, 467, 2, 47, 2, 3],
    #[2, 5, 2, 3, 2, 3, 2, 29, 2, 11, 2],
    #[2, 3, 2, 19, 2, 467, 2, 3, 2, 3, 2],
    #[139, 2, 3, 2, 0, 2, 43, 2, 5, 2, 3],
    #[2, 191, 2, 5, 2, 11, 2, 751, 2, 19, 2],
    #[2, 89, 2, 3, 2, 3, 2, 5, 2, 7, 2],
    #[3, 2, 7, 2, 3, 2, 5, 2, 3, 2, 137],
    #[2, 7, 2, 5, 2, 11, 2, 17, 2, 71, 2],
    #[2, 3, 2, 7, 2, 433, 2, 3, 2, 3, 2],
    #[5, 2, 17, 2, 7, 2, 3, 2, 0, 2, 5],
    #[2, 3, 2, 7, 2, 269, 2, 3, 2, 3, 2],
    #[2, 3, 2, 7, 2, 5, 2, 3, 2, 3, 2],
    #[3, 2, 7, 2, 3, 2, 7, 2, 3, 2, 5],
    #[2, 19, 2, 3, 2, 3, 2, 13, 2, 17, 2],
    #[2, 71, 2, 17, 2, 11, 2, 29, 2, 5, 2],
    #[3, 2, 17, 2, 3, 2, 199, 2, 3, 2, 0]]

private def candidateFactor (s t : ℕ) : ℕ := (factorTable.getD s #[]).getD t 0

/-- Each excluded candidate comes with an explicit proper factor. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem factorCheck :
    ∀ (s : Fin 31) (t : Fin 11),
      let p := 932633 - (Nat.fib s.val + Nat.fib (3 * t.val) / 2)
      let d := candidateFactor s.val t.val
      2 ≤ p → Odd p → 0 < s.val → 0 < t.val →
      Profile p s.val t.val ∨ (2 ≤ d ∧ d < p ∧ d ∣ p) := by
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
    have hp₂ := hp.two_le
    rw [hpEq] at hp hp₂ ho ⊢
    rcases factorCheck ⟨s,hslt⟩ ⟨t,htlt⟩ hp₂ ho hs ht with hprofile | ⟨h₂, hlt, hd⟩
    · exact hprofile
    · rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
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

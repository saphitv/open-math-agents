import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! A finite certificate for the open tail of OEIS A154417. -/

namespace OMA.FibPrime

/-- A small set of index pairs covering the entire tested interval. -/
private def shifts : List (ℕ × ℕ) :=
  [(1,5), (3,5), (4,5), (13,4), (5,5), (3,1), (5,2), (13,1),
   (4,1), (6,5), (1,1), (9,1), (3,3), (9,4), (11,4), (12,2),
   (13,2), (3,2), (6,4)]

private def offset (s t : ℕ) : ℕ := Nat.fib s + Nat.fib (3 * t) / 2

/-- Kernel-computable primality test using only divisors up to the square root. -/
private def TrialPrime (bound p : ℕ) : Prop :=
  2 ≤ p ∧ ∀ d : Fin bound, 2 ≤ d.val → d.val * d.val ≤ p → ¬ d.val ∣ p

private instance (bound p : ℕ) : Decidable (TrialPrime bound p) := by
  unfold TrialPrime
  infer_instance

private theorem trialPrime_iff {bound p : ℕ} (hb : p < bound * bound) :
    TrialPrime bound p ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨htwo, htest⟩
    refine ⟨htwo, fun d hd hle => ?_⟩
    exact htest ⟨d, hle.trans_lt (Nat.sqrt_lt.mpr hb)⟩ hd (Nat.le_sqrt.mp hle)
  · rintro ⟨htwo, hprime⟩
    exact ⟨htwo, fun d hd hle => hprime d.val hd (Nat.le_sqrt.mpr hle)⟩

private def check (n : ℕ) (st : ℕ × ℕ) : Bool :=
  decide (0 < st.1 ∧ 0 < st.2 ∧ Odd (n - offset st.1 st.2) ∧ TrialPrime 32 (n - offset st.1 st.2))

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem shiftsCheck :
    ∀ (a : Fin 16) (b : Fin 64), 300 < 64 * a.val + b.val →
      shifts.any (check (64 * a.val + b.val)) = true := by
  decide +kernel

/-- Every integer from 301 to 1023 has the required representation. -/
theorem checked_range_1023 (n : ℕ) (hlo : 300 < n) (hhi : n < 1024) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ 0 < s ∧ 0 < t ∧
      p + Nat.fib s + Nat.fib (3 * t) / 2 = n := by
  let a : Fin 16 := ⟨n / 64, by omega⟩
  let b : Fin 64 := ⟨n % 64, Nat.mod_lt _ (by decide)⟩
  have hn : 64 * a.val + b.val = n := Nat.div_add_mod n 64
  have h := shiftsCheck a b (hn.symm ▸ hlo)
  rw [hn] at h
  obtain ⟨⟨s,t⟩, _, hp⟩ := List.any_eq_true.mp h
  have hc : 0 < s ∧ 0 < t ∧ Odd (n - offset s t) ∧ TrialPrime 32 (n - offset s t) :=
    of_decide_eq_true hp
  obtain ⟨hs,ht,ho,htrial⟩ := hc
  have hb : n - offset s t < 32 * 32 := (Nat.sub_le _ _).trans_lt hhi
  have hp := (trialPrime_iff hb).mp htrial
  have hpos := hp.pos
  refine ⟨n - offset s t,s,t,hp,ho,hs,ht,?_⟩
  unfold offset at *
  omega

#print axioms checked_range_1023

end OMA.FibPrime

import FormalConjectures.Wikipedia.PierpontPrime
import Mathlib

/-! A one-exponent primality certificate for the interior of the Pierpont exponent grid. -/

namespace PierpontTest

abbrev E (a b : ℕ) := 2^a*3^b
abbrev P (a b : ℕ) := 6*E a b+1

theorem form (a b : ℕ) : P a b = 2^(a+1)*3^(b+1)+1 := by
  simp only [P,E,pow_succ]; ring

theorem small {q a b : ℕ} (prime : q.Prime) (h : q ∣ P a b - 1) : q=2 ∨ q=3 := by
  rw [form,Nat.add_sub_cancel] at h
  rcases prime.dvd_mul.mp h with d | d
  · exact Or.inl ((Nat.dvd_prime Nat.prime_two).mp (prime.dvd_of_dvd_pow d) |>.resolve_left prime.ne_one)
  · exact Or.inr ((Nat.dvd_prime Nat.prime_three).mp (prime.dvd_of_dvd_pow d) |>.resolve_left prime.ne_one)

/-- A Pierpont candidate with both exponents positive is prime exactly when some base
raised to one sixth of the predecessor solves the sixth cyclotomic polynomial. -/
theorem test (a b : ℕ) : PierpontPrime.IsPierpontPrime (P a b) ↔
    ∃ g : ZMod (P a b), let z := g^(E a b); z^2-z+1=0 := by
  let e := E a b
  let n := P a b
  have he : 0 < e := by dsimp [e,E]; positivity
  have hn : n-1 = e*6 := by dsimp [n,P,e]; omega
  have h2 : (n-1)/2=e*3 := by omega
  have h3 : (n-1)/3=e*2 := by omega
  constructor
  · rintro ⟨hp,_⟩
    let : Fact n.Prime := ⟨hp⟩
    obtain ⟨g,h,d⟩ := reverse_lucas_primality n hp
    refine ⟨g,?_⟩
    let z := g^e
    change z^2-z+1=0
    have z6 : z^6=1 := by simpa only [hn,pow_mul] using h
    have z3 : z^3≠1 := by simpa only [h2,pow_mul] using d 2 Nat.prime_two (by omega)
    have z2 : z^2≠1 := by simpa only [h3,pow_mul] using d 3 Nat.prime_three (by omega)
    have prod₁ : (z^3-1)*(z^3+1)=0 := by linear_combination z6
    have z3neg := (mul_eq_zero.mp prod₁).resolve_left (sub_ne_zero.mpr z3)
    have prod₂ : (z+1)*(z^2-z+1)=0 := by linear_combination z3neg
    apply (mul_eq_zero.mp prod₂).resolve_left
    intro bad
    apply z2
    linear_combination (z-1)*bad
  · rintro ⟨g,h⟩
    let z : ZMod n := g^e
    change z^2-z+1=0 at h
    have z3 : z^3+1=0 := by linear_combination (z+1)*h
    have z6 : z^6=1 := by linear_combination (z^3-1)*z3
    have nz (k : ℕ) (hk : 0<k) (hkn : k<n) : (k : ZMod n) ≠ 0 := by
      exact fun H => (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff ..).mp H)).not_gt hkn
    have nval : n = 6*e+1 := rfl
    have z3ne : z^3≠1 := by
      intro bad
      apply nz 2 (by decide) (by omega)
      push_cast
      linear_combination z3 - bad
    have z2ne : z^2≠1 := by
      intro bad
      apply nz 3 (by decide) (by omega)
      push_cast
      linear_combination (z+2)*(h-bad) + bad
    refine ⟨lucas_primality n g ?_ ?_,a+1,b+1,form a b⟩
    · simpa only [hn,pow_mul] using z6
    · intro q hq hd
      rcases small hq hd with rfl | rfl
      · simpa only [h2,pow_mul] using z3ne
      · simpa only [h3,pow_mul] using z2ne

#print axioms test
theorem binaryPower {M : Type*} [Monoid M] (k : ℕ) (a : M) : npowBinRec k a = a^k := by
  induction k with
  | zero => rw [npowBinRec_zero,pow_zero]
  | succ k ih => rw [npowBinRec_succ,ih,pow_succ]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
set_option exponentiation.threshold 2048 in
/-- A kernel-checked certificate using base 11 for the 2566-bit diagonal example. -/
theorem example_992 : PierpontPrime.IsPierpontPrime (2^992*3^993+1) := by
  rw [← form 991 992]
  apply (test 991 992).mpr
  refine ⟨11,?_⟩
  simp only [← binaryPower (E 991 992)]
  decide +kernel

#print axioms example_992
end PierpontTest

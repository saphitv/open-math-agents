import OMAReductions.R_oeis_a240131_R1

namespace OMA.GaussianPrimeWitness

open OMA.R_oeis_a240131_R1

/-- Once the norm exceeds (p+2), allowing higher odd prime powers does not
enlarge the witness set of exceptional real parts. -/
theorem large_witness_iff {p : ℕ} (hp : p.Prime) :
    (∃ a k s : ℕ, 0 < k ∧ (a^2+k^2).Prime ∧ p+2 < a^2+k^2 ∧
      (s = 0 ∨ (2*s+1).Prime) ∧ ((⟨a,k⟩ : GaussianInt)^(2*s+1)).re.natAbs = p) ↔
    ∃ k : ℕ, 0 < k ∧ (p^2+k^2).Prime := by
  constructor
  · rintro ⟨a,k,s,hk,hq,hl,hs,he⟩
    rcases extract_or_exception p a k s hp hs he with rfl | ⟨rfl,_,hb⟩
    · exact ⟨k,hk,hq⟩
    · have hkbound : k^2 ≤ (2*s+1)*k^2 := Nat.le_mul_of_pos_left _ (by omega)
      simp only [one_pow] at hl
      omega
  · rintro ⟨k,hk,hq⟩
    have hk' : 1 ≤ k := by omega
    refine ⟨p,k,0,hk,hq,?_,Or.inl rfl,by simp⟩
    nlinarith [hp.two_le, Nat.mul_self_le_mul_self hk']

/-- H2 is equivalent to finding a prime point for each exceptional real
part. The input bound on the Gaussian norm follows from the assumptions. -/
theorem h2_iff_exceptional_prime_points :
    H2 ↔ ∀ b t : ℕ, 0 < b → (1+b^2).Prime → (2*t+1).Prime →
      let p := ((⟨1,b⟩ : GaussianInt)^(2*t+1)).re.natAbs
      p.Prime → ∃ k : ℕ, 0 < k ∧ (p^2+k^2).Prime := by
  constructor
  · intro h b t hb hq hr p hp
    exact (large_witness_iff hp).1
      (h b t hb hq hr hp (exceptional_bound b t p hp hr rfl))
  · intro h b t hb hq hr p hp _
    exact (large_witness_iff hp).2 (h b t hb hq hr hp)

/-- The sign before taking absolute value determines which neighbor of p
is a multiple of the search modulus. -/
theorem exceptional_signed_divisibility (b t p : ℕ) (hr : (2*t+1).Prime)
    (he : ((⟨1,b⟩ : GaussianInt)^(2*t+1)).re.natAbs = p) :
    let m := ((2*t+1 : ℕ) : ℤ) * (b : ℤ)^2
    m ∣ (p : ℤ) - 1 ∨ m ∣ (p : ℤ) + 1 := by
  let x := ((⟨1,b⟩ : GaussianInt)^(2*t+1)).re
  have hd : ((2*t+1 : ℕ) : ℤ) * (b : ℤ)^2 ∣ x - 1 := exceptional_divisor b t hr
  have hs : x = (p : ℤ) ∨ x = -(p : ℤ) :=
    Int.natAbs_eq_natAbs_iff.mp (by simpa using he)
  rcases hs with hs | hs
  · exact Or.inl (hs ▸ hd)
  · have hx : x - 1 = -((p : ℤ) + 1) := by rw [hs]; ring
    rw [hx, dvd_neg] at hd
    exact Or.inr hd

/-- The only positive odd imaginary coordinate with prime norm on
the line of real part 1 is 1 itself. -/
theorem one_or_even_of_prime_norm (b : ℕ) (hb : 0 < b)
    (hp : (1+b^2).Prime) : b = 1 ∨ b % 2 = 0 := by
  rcases hp.eq_two_or_odd with he | ho
  · left
    by_contra hne
    have hb' : 2 ≤ b := by omega
    nlinarith [Nat.mul_self_le_mul_self hb']
  · right
    by_contra hne
    have hodd : b % 2 = 1 := by omega
    rw [pow_two, Nat.add_mod 1 (b * b) 2, Nat.mul_mod b b 2, hodd] at ho
    norm_num at ho

/-- The real and imaginary absolute values of odd powers of (1+i)
are both powers of two. -/
private theorem one_one_pow (t : ℕ) :
    let z : GaussianInt := ⟨1,1⟩
    (z^(2*t+1)).re.natAbs = 2^t ∧ (z^(2*t+1)).im.natAbs = 2^t := by
  let z : GaussianInt := ⟨1,1⟩
  change (z^(2*t+1)).re.natAbs = 2^t ∧ (z^(2*t+1)).im.natAbs = 2^t
  have hre : (z^2).re = 0 := by decide
  have him : (z^2).im = 2 := by decide
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 2*(t+1)+1 = (2*t+1)+2 by omega, pow_add, pow_succ (2 : ℕ) t]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, hre, him, mul_zero, zero_add, add_zero,
      neg_one_mul, Int.natAbs_mul, Int.natAbs_neg, show (2 : ℤ).natAbs = 2 by rfl,
      ih.1, ih.2, and_self]

/-- The odd imaginary coordinate case of the exact H2 input admits the
single real prime p = 2, with direct witness k = 1. -/
theorem odd_exceptional_prime_point (b t : ℕ) (hb : 0 < b) (ho : b % 2 = 1)
    (hq : (1+b^2).Prime)
    (hp : ((⟨1,b⟩ : GaussianInt)^(2*t+1)).re.natAbs.Prime) :
    let p := ((⟨1,b⟩ : GaussianInt)^(2*t+1)).re.natAbs
    ∃ k : ℕ, 0 < k ∧ (p^2+k^2).Prime := by
  obtain rfl | he := one_or_even_of_prime_norm b hb hq
  · change Nat.Prime ((⟨1,1⟩ : GaussianInt)^(2*t+1)).re.natAbs at hp
    have h := (one_one_pow t).1
    rw [h] at hp
    have ht := hp.eq_one_of_pow
    subst t
    exact ⟨1, by decide, by decide⟩
  · omega

end OMA.GaussianPrimeWitness
#print axioms OMA.GaussianPrimeWitness.large_witness_iff
#print axioms OMA.GaussianPrimeWitness.h2_iff_exceptional_prime_points
#print axioms OMA.GaussianPrimeWitness.exceptional_signed_divisibility
#print axioms OMA.GaussianPrimeWitness.one_or_even_of_prime_norm
#print axioms OMA.GaussianPrimeWitness.odd_exceptional_prime_point

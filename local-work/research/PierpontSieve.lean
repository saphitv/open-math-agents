import FormalConjectures.Wikipedia.PierpontPrime
import Mathlib

/-! Finite-sieve and factorization results for the Pierpont exponent grid. -/

namespace PierpontSieve

/-- Congruence modulo the square retains the old factor and supplies a coprime cofactor. -/
theorem grow {x y : ℕ} (hx : 0 < x) (hxy : x < y) (h : x ≡ y [MOD x^2]) :
    x.primeFactors.card < y.primeFactors.card := by
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hxy.le).mp h
  have e : y = x * (x*k+1) := by
    calc
      y = x + (y-x) := by omega
      _ = _ := by rw [hk]; ring
  have hpos : 1 < x*k+1 := by
    by_contra! bad
    have one : x*k+1 = 1 := by omega
    rw [one,mul_one] at e
    omega
  have cop : x.Coprime (x*k+1) := by simp
  have hz : 0 < (x*k+1).primeFactors.card := by
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hpos.ne'
    exact Finset.card_pos.mpr ⟨q,Nat.mem_primeFactors.mpr ⟨hq,hd,by omega⟩⟩
  rw [e,Nat.primeFactors_mul hx.ne' (by omega),Finset.card_union_of_disjoint cop.disjoint_primeFactors]
  omega

def value (b a t : ℕ) := a*b^t+1

theorem shift {b a t u : ℕ} (hb : 1 < b) (ha : 0 < a) (ht : 0 < t) (hu : 0 < u)
    (hdiv : (value b a t ^ 2).totient ∣ u) :
    (value b a t).primeFactors.card < (value b a (t+u)).primeFactors.card := by
  let x := value b a t
  have d : b ∣ a*b^t := dvd_mul_of_dvd_right (dvd_pow_self b ht.ne') a
  have co : b.Coprime x := by
    obtain ⟨z,hz⟩ := d
    simp [x,value,hz]
  have hp := Nat.ModEq.pow_totient (co.pow_right 2)
  obtain ⟨k,hk⟩ := hdiv
  have period : b^u ≡ 1 [MOD x^2] := by
    rw [hk,pow_mul]
    simpa using hp.pow k
  apply grow (by unfold value; omega)
  · unfold value
    exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hb (by omega)) ha) 1
  · simpa [x,value,pow_add,mul_assoc] using ((period.symm.mul_left (a*b^t)).add_right 1)

/-- All members of a finite family acquire many prime factors at one common exponent,
with that exponent in a prescribed progression and beyond a prescribed bound. -/
theorem simultaneous (b : ℕ) (hb : 1 < b) (A : Finset ℕ) (positive : ∀ a ∈ A, 0 < a)
    (r d : ℕ) (hd : 0 < d) (K N : ℕ) :
    ∃ t > N, t ≡ r [MOD d] ∧ ∀ a ∈ A, K ≤ (value b a t).primeFactors.card := by
  induction K with
  | zero =>
    refine ⟨r+d*(N+1),by nlinarith,?_,by simp⟩
    simp [Nat.ModEq]
  | succ K ih =>
    obtain ⟨t,ht,hr,H⟩ := ih
    let f := fun a => (value b a t ^ 2).totient
    let u := d * ∏ a ∈ A, f a
    have hu : 0 < u := Nat.mul_pos hd (Finset.prod_pos fun a _ =>
      Nat.totient_pos.mpr (pow_pos (Nat.succ_pos _) _))
    refine ⟨t+u,by omega,?_,?_⟩
    · exact ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right d _)).add_left t).trans (by simpa using hr)
    intro a ha
    have hdiv : f a ∣ u := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem f ha) d
    exact (H a ha).trans_lt (shift hb (positive a ha) (by omega) hu hdiv)

theorem rectangles (K L N r d : ℕ) (hd : 0 < d) :
    ∃ t > N, t ≡ r [MOD d] ∧ ∀ i < L, ∀ j < L,
      K ≤ (2^(t+i)*3^(t+j)+1).primeFactors.card := by
  let grid := Finset.range L ×ˢ Finset.range L
  let coeff := fun z : ℕ × ℕ => 2^z.1*3^z.2
  obtain ⟨t,ht,hr,h⟩ := simultaneous 6 (by decide) (grid.image coeff) (by
    intro a ha
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp ha
    dsimp [coeff]; positivity) r d hd K N
  refine ⟨t,ht,hr,?_⟩
  intro i hi j hj
  have h' := h (coeff (i,j)) (Finset.mem_image_of_mem _ (Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩))
  have e : 2^(t+i)*3^(t+j)+1 = value 6 (coeff (i,j)) t := by
    dsimp [value,coeff]
    rw [show 6=2*3 by decide,mul_pow,pow_add,pow_add]
    ring
  exact e ▸ h'

#print axioms rectangles

/-- The simultaneous lower bound persists along an entire arithmetic progression. -/
theorem progression (b : ℕ) (hb : 1 < b) (A : Finset ℕ) (pos : ∀ a ∈ A, 0 < a)
    (r d : ℕ) (hd : 0 < d) (K N : ℕ) :
    ∃ t > N, ∃ L > 0, ∀ k : ℕ, (t+L*k) ≡ r [MOD d] ∧
      ∀ a ∈ A, K ≤ (value b a (t+L*k)).primeFactors.card := by
  obtain ⟨t,ht,hr,H⟩ := simultaneous b hb A pos r d hd K N
  let f := fun a => (value b a t ^ 2).totient
  let L := d * ∏ a ∈ A, f a
  have hL : 0 < L := Nat.mul_pos hd (Finset.prod_pos fun a _ =>
    Nat.totient_pos.mpr (pow_pos (Nat.succ_pos _) _))
  refine ⟨t,ht,L,hL,fun k => ⟨?_,?_⟩⟩
  · have h : d ∣ L*k := dvd_mul_of_dvd_left (dvd_mul_right d _) k
    simpa using ((Nat.modEq_zero_iff_dvd.mpr h).add_left t).trans (by simpa using hr)
  · intro a ha
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using H a ha
    have hdiv : f a ∣ L := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem f ha) d
    exact (H a ha).trans (shift hb (pos a ha) (by omega) (Nat.mul_pos hL hk)
      (dvd_mul_of_dvd_left hdiv k)).le

/-- Consecutive exponents avoid a common odd-power factorization. -/
theorem primitive_value (t : ℕ) : 2^t*3^(t+1)+1 = value 6 3 t := by
  simp only [value,pow_succ,show 6 = 2*3 by decide,mul_pow]
  ring

theorem rough {B t : ℕ} (ht : 0 < t) (hB : B.factorial ∣ t) :
    ∀ q ∈ (value 6 3 t).primeFactors, B < q := by
  intro q hq
  obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp hq
  by_contra! le
  by_cases h6 : q ∣ 6
  · have d : q ∣ 3 * 6^t := dvd_mul_of_dvd_right (h6.trans (dvd_pow_self 6 ht.ne')) 3
    have one := (Nat.dvd_add_right d).mp div
    exact prime.not_dvd_one one
  have period := Nat.ModEq.pow_totient (prime.coprime_iff_not_dvd.mpr h6).symm
  obtain ⟨j,hj⟩ := (Nat.dvd_factorial (by have := prime.two_le; omega : 0<q-1)
    (by omega : q-1 ≤ B)).trans hB
  rw [Nat.totient_prime prime] at period
  have powcong : 6^t ≡ 1 [MOD q] := by rw [hj,pow_mul]; simpa using period.pow j
  have con : value 6 3 t ≡ 4 [MOD q] := (powcong.mul_left 3).add_right 1
  have d4 := (con.dvd_iff (dvd_refl q)).mp div
  have d2 := prime.dvd_of_dvd_pow (show q ∣ 2^2 from d4)
  exact h6 (d2.trans (by decide : 2 ∣ 6))

/-- Given any bound on the primes used in a sieve and any requested factor count,
a whole progression on the primitive diagonal escapes the sieve with that many factors. -/
theorem rough_with_many_factors (B K N : ℕ) :
    ∃ t > N, ∃ L > 0, ∀ k : ℕ,
      let u := t+L*k
      let n := 2^u*3^(u+1)+1
      K ≤ n.primeFactors.card ∧ ∀ q ∈ n.primeFactors, B < q := by
  obtain ⟨t,ht,L,hL,h⟩ := progression 6 (by decide) {3}
    (by simp) 0 B.factorial (Nat.factorial_pos _) K N
  refine ⟨t,ht,L,hL,?_⟩
  intro k
  dsimp only
  rw [primitive_value]
  exact ⟨(h k).2 3 (by simp), rough (by omega) (Nat.modEq_zero_iff_dvd.mp (h k).1)⟩

#print axioms rough_with_many_factors
end PierpontSieve

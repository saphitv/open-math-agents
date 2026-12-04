import Mathlib

namespace A227898

/-- The signed quadratic agrees with the conjecture's natural subtraction when r < n. -/
def residueProduct {q : ℕ} (n r : ZMod q) : ZMod q :=
  r * (r + 6) * (n + (n - r)^2)

lemma local_admissibility {q : ℕ} (hq : q.Prime) :
    ∀ n : ZMod q, ∃ r : ZMod q, residueProduct n r ≠ 0 := by
  by_cases hsmall : q ≤ 9
  · interval_cases q <;> first | decide | norm_num at hq
  have : Fact q.Prime := ⟨hq⟩
  intro n
  have nz (k : ℕ) (hk : 0 < k) (hk' : k ≤ 9) : (k : ZMod q) ≠ 0 := by
    intro h
    have := Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k q).mp h)
    omega
  by_contra! allzero
  have quad (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 3) :
      n + (n - (k : ZMod q))^2 = 0 := by
    have h := allzero (k : ZMod q)
    have hshift : (k : ZMod q) + 6 ≠ 0 := by
      exact_mod_cast (show ((k + 6 : ℕ) : ZMod q) ≠ 0 from nz _ (by omega) (by omega))
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (nz _ hk (by omega)) hshift)
  have h1 := quad 1 (by decide) (by decide)
  have h2 := quad 2 (by decide) (by decide)
  have h3 := quad 3 (by decide) (by decide)
  apply nz 2 (by decide) (by decide)
  push_cast at *
  linear_combination h1 - 2 * h2 + h3

lemma simultaneous_admissibility (n : ℕ) (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    ∃ r : ℕ, r < ∏ q ∈ S, q ∧
      ∀ q ∈ S, residueProduct (n : ZMod q) (r : ZMod q) ≠ 0 := by
  classical
  let a (q : ℕ) : ℕ := if h : q.Prime then
    (Classical.choose (local_admissibility h (n : ZMod q))).val else 0
  have hn : ∀ q ∈ S, id q ≠ 0 := fun q hq => (hS q hq).ne_zero
  have hc : Set.Pairwise (S : Set ℕ) (fun i j => (id i).Coprime (id j)) := by
    intro i hi j hj hij
    exact (Nat.coprime_primes (hS i hi) (hS j hj)).mpr hij
  let r := Nat.chineseRemainderOfFinset a id S hn hc
  refine ⟨r.val, Nat.chineseRemainderOfFinset_lt_prod a id hn hc, ?_⟩
  intro q hq
  have : NeZero q := ⟨(hS q hq).ne_zero⟩
  have he := (ZMod.natCast_eq_natCast_iff r.val (a q) q).mpr (r.property q hq)
  rw [he]
  simpa [a, hS q hq] using Classical.choose_spec (local_admissibility (hS q hq) (n : ZMod q))

lemma bounded_sieve_witness (n : ℕ) (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime)
    (hn : 2 * (∏ q ∈ S, q) < n) :
    ∃ p : ℕ, 0 < p ∧ p < n ∧
      ∀ q ∈ S, ¬ q ∣ p * (p + 6) * (n + (n - p)^2) := by
  obtain ⟨r, hr, good⟩ := simultaneous_admissibility n S hS
  let W := ∏ q ∈ S, q
  change r < W at hr
  change 2 * W < n at hn
  have hp : r + W < n := by omega
  refine ⟨r + W, by omega, hp, ?_⟩
  intro q hq hd
  have hw : q ∣ W := Finset.dvd_prod_of_mem id hq
  have hw0 := (ZMod.natCast_eq_zero_iff W q).mpr hw
  have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hd
  push_cast [Nat.cast_sub hp.le] at hz
  exact (good q hq) (by simpa [residueProduct, hw0] using hz)

/-- Along factorial-minus-one inputs the conjectured witnesses must also avoid
all prescribed small prime divisors of the intermediate shift p + 2. -/
lemma witnesses_avoid_small_factors
    (h : ∀ n : ℕ, 906 < n → ∃ p : ℕ,
      p.Prime ∧ p < n ∧ (p + 6).Prime ∧ (n + (n - p)^2).Prime) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ (p + 6).Prime ∧
      ∀ q : ℕ, q.Prime → q ≤ B → ¬ q ∣ p + 2 := by
  let F := (B + 908).factorial
  have hf : B + 908 ≤ F := Nat.self_le_factorial _
  let n := F - 1
  have hsucc : n + 1 = F := by dsimp [n]; omega
  obtain ⟨p, hp, hpn, h6, hQ⟩ := h n (by omega)
  have avoid (q : ℕ) (hq : q.Prime) (hb : q ≤ B) : ¬ q ∣ p * (p + 2) := by
    have hF : q ∣ F := Nat.dvd_factorial hq.pos (by omega : q ≤ B + 908)
    have hzero := (ZMod.natCast_eq_zero_iff (n + 1) q).mpr (hsucc ▸ hF)
    push_cast at hzero
    have hn : (n : ZMod q) = -1 := by linear_combination hzero
    intro hd
    have hprod := (ZMod.natCast_eq_zero_iff _ q).mpr hd
    push_cast at hprod
    have hdiv : q ∣ n + (n - p)^2 := by
      apply (ZMod.natCast_eq_zero_iff _ q).mp
      push_cast [Nat.cast_sub hpn.le]
      rw [hn]
      linear_combination hprod
    have heq := (Nat.dvd_prime_two_le hQ hq.two_le).mp hdiv
    omega
  refine ⟨p, ?_, hp, h6, fun q hq hb hd => avoid q hq hb (dvd_mul_of_dvd_right hd _)⟩
  by_contra! hb
  exact avoid p hp hb (dvd_mul_right _ _)

end A227898

#print axioms A227898.bounded_sieve_witness
#print axioms A227898.witnesses_avoid_small_factors

import OMAReductions.R_OeisA262880_conjecture_1_R3
import Mathlib

/-! Prime-power solubility for the completed-square form of OEIS A262880 (i). -/
namespace OMA.A262880Local

/-- Every number of the form (8n+1) has an odd square root modulo (8\cdot 2^j). -/
private theorem squareRoot_eight_mul_pow (n j : ℕ) :
    ∃ u : ℕ, Odd u ∧ Nat.ModEq (8 * 2 ^ j) (u ^ 2) (8 * n + 1) := by
  induction j with
  | zero =>
      refine ⟨1, ⟨0, by decide⟩, Nat.modEq_iff_dvd.mpr ⟨n, ?_⟩⟩
      push_cast
      ring
  | succ j ih =>
      obtain ⟨u, hu, h⟩ := ih
      obtain ⟨a, ha⟩ := Nat.modEq_iff_dvd.mp h
      let d : ℕ := 2 ^ j
      have ha' : 8 * (n : ℤ) + 1 - (u : ℤ) ^ 2 = 8 * (d : ℤ) * a := by
        dsimp [d]
        push_cast at ha ⊢
        exact ha
      have hmod : 8 * 2 ^ (j + 1) = 16 * d := by
        simp only [pow_succ, d]
        ring
      rw [hmod]
      by_cases he : Even a
      · obtain ⟨b, hb⟩ := he
        refine ⟨u, hu, Nat.modEq_iff_dvd.mpr ⟨b, ?_⟩⟩
        push_cast
        linear_combination ha' + 8 * (d : ℤ) * hb
      · obtain ⟨t, ht⟩ := hu
        have ho : Odd a := Int.not_even_iff_odd.mp he
        obtain ⟨b, hb⟩ := ho
        refine ⟨u + 4*d, ⟨t + 2*d, by omega⟩, Nat.modEq_iff_dvd.mpr ⟨b-t-d, ?_⟩⟩
        push_cast
        have ht' : (u : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
        linear_combination ha' + 8 * (d : ℤ) * hb - 8 * (d : ℤ) * ht'

/-- The 2-adic branch needs no cubes. The same proof works for any coefficients. -/
theorem two_adic_local (n b c k : ℕ) :
    ∃ u x y z : ℕ, Nat.Coprime u 2 ∧
      Nat.ModEq (2 ^ k) (u ^ 2 + 8 * (x ^ 3 + b * y ^ 3 + c * z ^ 3)) (8*n+1) := by
  obtain ⟨u, hu, h⟩ := squareRoot_eight_mul_pow n k
  refine ⟨u, 0, 0, 0, ?_, ?_⟩
  · exact (Nat.coprime_two_right).2 hu
  · simpa using h.of_dvd (show 2^k ∣ 8 * 2^k from dvd_mul_left _ _)


/-- Lift an odd-prime unit square root while keeping the other summands fixed. -/
theorem odd_prime_square_lift (p u c n : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hu : Nat.Coprime u p) (h : Nat.ModEq p (u^2+c) n) (k : ℕ) :
    ∃ v : ℕ, Nat.Coprime v p ∧ Nat.ModEq (p^k) (v^2+c) n := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  have hpos : ∀ j, ∃ v : ℕ, Nat.Coprime v p ∧ Nat.ModEq (p^(j+1)) (v^2+c) n := by
    intro j
    induction j with
    | zero => exact ⟨u, hu, by simpa using h⟩
    | succ j ih =>
      obtain ⟨v, hv, he⟩ := ih
      obtain ⟨a, ha⟩ := Nat.modEq_iff_dvd.mp he
      let d := p ^ (j+1)
      have hd₀ : (d : ZMod p) = 0 := by
        simp [d, pow_succ]
      have hv₀ : (v : ZMod p) ≠ 0 := fun h₀ =>
        hp.coprime_iff_not_dvd.mp hv.symm ((ZMod.natCast_eq_zero_iff v p).mp h₀)
      have htwo : (2 : ZMod p) ≠ 0 := by
        change ((2 : ℕ) : ZMod p) ≠ 0
        rw [ne_eq, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hp Nat.prime_two]
        exact hp2
      let r := (a : ZMod p) / (2*(v : ZMod p))
      let t : ℕ := r.val
      have ht : (t : ZMod p) = r := ZMod.natCast_zmod_val r
      have hm : (2 : ZMod p)*(v : ZMod p)*(t : ZMod p) = (a : ZMod p) := by
        rw [ht, mul_comm]
        exact div_mul_cancel₀ _ (mul_ne_zero htwo hv₀)
      have herr : ((a - 2*(v : ℤ)*(t : ℤ) : ℤ) : ZMod p) = 0 := by
        push_cast
        rw [hm, sub_self]
      obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp herr
      have hnew : Nat.Coprime (v+d*t) p := by
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd, ← ZMod.natCast_eq_zero_iff]
        push_cast
        simpa [hd₀] using hv₀
      refine ⟨v+d*t, hnew, Nat.modEq_iff_dvd.mpr ⟨b - (p:ℤ)^j*(t:ℤ)^2, ?_⟩⟩
      have hnext : p ^ (j+1+1) = d*p := by rfl
      rw [hnext]
      have hd : (d : ℤ) = (p:ℤ)^j * (p:ℤ) := by simp [d, pow_succ]
      have ha' : (n:ℤ) - ((v:ℤ)^2 + (c:ℤ)) = (d:ℤ)*a := by
        dsimp [d]
        push_cast at ha ⊢
        exact ha
      push_cast
      linear_combination ha' + (d:ℤ)*hb - (d:ℤ)*(t:ℤ)^2*hd
  cases k with
  | zero => exact ⟨u, hu, by simp [Nat.ModEq, Nat.mod_one]⟩
  | succ k => exact hpos k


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


/-- The unused third cube may be zero for every prime-power modulus. -/
theorem prime_power_local (p b c n k : ℕ) (hp : p.Prime)
    (hb : 1 ≤ b) (hb' : b ≤ 4) :
    ∃ u x y z : ℕ, Nat.Coprime u p ∧
      Nat.ModEq (p^k) (u^2+8*(x^3+b*y^3+c*z^3)) (8*n+1) := by
  by_cases hp2 : p = 2
  · subst p
    exact two_adic_local n b c k
  · obtain ⟨u,x,y,hu,h⟩ := odd_prime_seed p b n hp hp2 hb hb'
    obtain ⟨v,hv,he⟩ := odd_prime_square_lift p u (8*(x^3+b*y^3)) (8*n+1) hp hp2 hu h k
    exact ⟨v,x,y,0,hv,by simpa using he⟩

end OMA.A262880Local


theorem OMA.solution : OMA.R_OeisA262880_conjecture_1_R3.H1 := by
  have bounds : ∀ bc ∈ OeisA262880.pairs1, 1 ≤ bc.1 ∧ bc.1 ≤ 4 := by
    decide +kernel
  intro bc hbc n p hp k
  exact OMA.A262880Local.prime_power_local p bc.1 bc.2 n k hp
    (bounds bc hbc).1 (bounds bc hbc).2

#print axioms OMA.solution

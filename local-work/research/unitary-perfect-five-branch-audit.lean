import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1_H3_R1

namespace OMA.FiveSupplyIterated

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2
  (odd_factor_two_mod_three dvd_n_of_dvd_component mem_S_of_mod3_eq_two)

/-- Every fifth-power layer adds a distinct prime congruent to 11 modulo 30. -/
theorem fifth_seeds {x k : ℕ} (hx : 0 < x) (h2 : x % 2 = 1)
    (h3 : x % 3 = 1) (h5 : x % 5 = 4) :
    ∃ r : Fin k ↪ ℕ, ∀ i, (r i).Prime ∧ r i % 30 = 11 ∧ r i ∣ x ^ (5 ^ k) + 1 := by
  let X (i : ℕ) := x ^ (5 ^ i)
  have Xnext (i : ℕ) : X (i + 1) = X i ^ 5 := by
    dsimp [X]
    rw [pow_succ (5 : ℕ) i, pow_mul]
  have hXpos (i : ℕ) : 0 < X i := pow_pos hx _
  have hX2 (i : ℕ) : X i % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr h2).pow)
  have hX3 (i : ℕ) : X i % 3 = 1 := by
    dsimp [X]
    rw [Nat.pow_mod, h3, one_pow]
    rfl
  have hX5 (i : ℕ) : X i % 5 = 4 := by
    induction i with
    | zero => simpa [X] using h5
    | succ i ih => rw [Xnext, Nat.pow_mod, ih]
  have hstep (i : ℕ) : X i + 1 ∣ X (i + 1) + 1 := by
    rw [Xnext, ← FiveLayer.component_mul (hXpos i)]
    exact dvd_mul_right _ _
  have hdvd (i j : ℕ) (hij : i ≤ j) : X i + 1 ∣ X j + 1 := by
    induction j, hij using Nat.le_induction with
    | base => exact dvd_refl _
    | succ j _ ih => exact ih.trans (hstep j)
  have hfresh (i : Fin k) : ∃ r : ℕ, r.Prime ∧ r % 30 = 11 ∧
      r ∣ X (i.val + 1) + 1 ∧ ¬ r ∣ X i.val + 1 := by
    have h5next : 5 ∣ 1 + X i.val ^ 5 := by
      rw [← Xnext]
      have hmod := hX5 (i.val + 1)
      omega
    obtain ⟨D, hD, hD3, hD2, _, shape⟩ :=
      FiveLayer.fifth_layer (hXpos i.val) (hX2 i.val) (hX3 i.val) h5next
    obtain ⟨r, hr, hr3, _⟩ := odd_factor_two_mod_three hD3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    have hr2 : r ≠ 2 := fun he => hD2 (he ▸ hrd)
    have hrOdd := hrp.eq_two_or_odd.resolve_left hr2
    obtain ⟨hn, hd⟩ := shape r hrp hrd
    refine ⟨r, hrp, by omega, ?_, hn⟩
    rw [Xnext, ← FiveLayer.component_mul (hXpos i.val), hD]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hrd _) _
  choose r hr using hfresh
  have distinct {i j : Fin k} (hij : i.val < j.val) : r i ≠ r j := by
    intro h
    have hd := (hr i).2.2.1.trans (hdvd (i.val + 1) j.val (by omega))
    exact (hr j).2.2.2 (h ▸ hd)
  refine ⟨⟨r, ?_⟩, ?_⟩
  · intro i j h
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact distinct hlt h
    · exact distinct hgt h.symm
  · intro i
    exact ⟨(hr i).1, (hr i).2.1, (hr i).2.2.1.trans (hdvd _ k i.isLt)⟩

/-- The new primes occur as repeated prime factors in the relevant unitary-perfect case. -/
theorem support_card_of_fifth_layers {n q a k : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (heven : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 0)
    (hq : q ∈ n.primeFactors) (he : n.factorization q = a * 5 ^ k)
    (h2 : q ^ a % 2 = 1) (h3 : q ^ a % 3 = 1) (h5 : q ^ a % 5 = 4) :
    k ≤ (S.filter fun p => p % 30 = 11).card := by
  classical
  obtain ⟨r, hr⟩ := fifth_seeds (k := k) (pow_pos (Nat.prime_of_mem_primeFactors hq).pos _) h2 h3 h5
  have hm (i : Fin k) : r i ∈ S.filter fun p => p % 30 = 11 := by
    obtain ⟨hp, hc, hd⟩ := hr i
    have hp2 : r i ≠ 2 := by omega
    have hc3 : r i % 3 = 2 := by omega
    rw [← pow_mul, ← he, Nat.add_comm] at hd
    exact Finset.mem_filter.mpr
      ⟨mem_S_of_mod3_eq_two h hS heven hp hp2 hc3 (dvd_n_of_dvd_component h hq hp hp2 hd), hc⟩
  let f (i : Fin k) : {p // p ∈ S.filter fun p => p % 30 = 11} := ⟨r i, hm i⟩
  have hf : Function.Injective f := fun _ _ hh => r.injective (congrArg Subtype.val hh)
  simpa [f] using Fintype.card_le_of_injective f hf

end OMA.FiveSupplyIterated
#print axioms OMA.FiveSupplyIterated.fifth_seeds
#print axioms OMA.FiveSupplyIterated.support_card_of_fifth_layers

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R2_H2_R1

namespace OMA.Erdos1052HighFermat

open F9Supply FermatNineData FermatNineObstructions
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22

private lemma lift_forbidden {n p d q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hd : 0 < d) (hval : d ∣ n.factorization p)
    (hcop : q.Coprime 2) (hq : q ∣ p ^ d + 1) (absent : ¬ q ∣ n) :
    2 * d ∣ n.factorization p :=
  lift_power_of_two hd hval (excluded_residue hn hp hpn hcop hq absent)

set_option maxRecDepth 8192 in
/-- The first three residues of the exponent at 1024006657 force distinct
repeated components. The component in the third residue also sharpens the
cardinality bound on repeated odd primes. -/
theorem next_repeated_components {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hE : 1024006657 ∣ n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hg : ∀ p ∈ S, 2626 ≤ p) (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (hsmall : ∀ p : ℕ, p.Prime → p ∣ n → p < 2100 → p ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ))
    (hadm : ∀ p ∈ S, S.card + 3 ≤ p)
    (hcost : (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097) :
    (n.factorization 1024006657 % 1024 = 512 → 5234689 ^ 16 ∣ n ∧ 5234689 ∈ S) ∧
    (n.factorization 1024006657 % 2048 = 1024 → 40961 ^ 2 ∣ n ∧ 40961 ∈ S) ∧
    (n.factorization 1024006657 % 4096 = 2048 → 12289 ^ 8 ∣ n ∧ 12289 ∈ S ∧ S.card ≤ 20) := by
  have absent {q : ℕ} (hp : q.Prime) (hlt : q < 2100)
      (hout : q ∉ ({2,3,5,7,19,31,223,607} : Finset ℕ)) : ¬ q ∣ n :=
    fun hq => hout (hsmall q hp hq hlt)
  refine ⟨?_, ?_, ?_⟩
  · intro he
    have hp : Nat.Prime 5234689 := by norm_num
    have hpn := required_divisor hn prime_1024006657 hE (by decide : Nat.Coprime 5234689 2)
      (by decide +kernel : 5234689 ∣ 1024006657 ^ 512 + 1) he
    have e2 := lift_power_of_two (by decide) (one_dvd _) (saturated_5 hn hs hg hp hpn h19 (by decide)
      (by decide : 5 ∣ 5234689 ^ 1 + 1))
    have e4 := lift_forbidden hn hp hpn (by decide) e2 (by decide : Nat.Coprime 13 2)
      (by decide : 13 ∣ 5234689 ^ 2 + 1) (absent (by norm_num) (by decide) (by decide))
    have e8 := lift_forbidden hn hp hpn (by decide) e4 (by decide : Nat.Coprime 17 2)
      (by decide : 17 ∣ 5234689 ^ 4 + 1) (absent (by norm_num) (by decide) (by decide))
    have e16 := lift_forbidden hn hp hpn (by decide) e8 (by decide : Nat.Coprime 193 2)
      (by decide : 193 ∣ 5234689 ^ 8 + 1) (absent (by norm_num) (by decide) (by decide))
    have hd := power_divides hn hp hpn e16
    exact ⟨hd, member hs hp (by decide) hd (by decide)⟩
  · intro he
    have hp : Nat.Prime 40961 := by norm_num
    have hpn := required_divisor hn prime_1024006657 hE (by decide : Nat.Coprime 40961 2)
      (by decide +kernel : 40961 ∣ 1024006657 ^ 1024 + 1) he
    have e2 := lift_power_of_two (by decide) (one_dvd _) (saturated_3 hn hs hg hp hpn h5 (by decide)
      (by decide : 3 ∣ 40961 ^ 1 + 1))
    have hd := power_divides hn hp hpn e2
    exact ⟨hd, member hs hp (by decide) hd (by decide)⟩
  · intro he
    have hp : Nat.Prime 12289 := by norm_num
    have hpn := required_divisor hn prime_1024006657 hE (by decide : Nat.Coprime 12289 2)
      (by decide +kernel : 12289 ∣ 1024006657 ^ 2048 + 1) he
    have e2 := lift_forbidden hn hp hpn (by decide) (one_dvd _) (by decide : Nat.Coprime 1229 2)
      (by decide : 1229 ∣ 12289 ^ 1 + 1) (absent (by norm_num) (by decide) (by decide))
    have e4 := lift_forbidden hn hp hpn (by decide) e2 (by decide : Nat.Coprime 181 2)
      (by decide : 181 ∣ 12289 ^ 2 + 1) (absent (by norm_num) (by decide) (by decide))
    have e8 := lift_forbidden hn hp hpn (by decide) e4 (by decide : Nat.Coprime 17 2)
      (by decide : 17 ∣ 12289 ^ 4 + 1) (absent (by norm_num) (by decide) (by decide))
    have hd := power_divides hn hp hpn e8
    have hm := member hs hp (by decide) hd (by decide)
    have lower (p : ℕ) (hp : p ∈ S) : (S.card : ℚ) + 3 ≤ p := by
      exact_mod_cast hadm p hp
    have one_le (p : ℕ) (hp : p ∈ S) :
        (1 : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ)) := by
      have h := lower p hp
      rw [le_div_iff₀ (by linarith)]
      linarith
    have factor := Finset.prod_le_prod_of_subset_of_one_le
      (f := fun p : ℕ => ((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ)))
      (Finset.singleton_subset_iff.mpr hm)
      (fun p hp => zero_le_one.trans (one_le p ((Finset.singleton_subset_iff.mpr hm) hp)))
      (fun p hp _ => one_le p hp)
    rw [Finset.prod_singleton] at factor
    have ratio := factor.trans hcost
    have denom := lower 12289 hm
    rw [div_le_iff₀ (by linarith)] at ratio
    have bound : (S.card : ℚ) < 21 := by linarith
    exact ⟨hd, hm, Nat.lt_succ_iff.mp (by exact_mod_cast bound)⟩

end OMA.Erdos1052HighFermat

#print axioms OMA.Erdos1052HighFermat.next_repeated_components

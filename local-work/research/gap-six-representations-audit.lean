import Mathlib

namespace OMA.GapSixRepresentations

/-- Nonvanishing of the four linear forms in a prospective representation. -/
def Avoids {m : ℕ} (residue coefficient q : ZMod m) : Prop :=
  q ≠ 0 ∧ q + 6 ≠ 0 ∧
    residue - coefficient * q ≠ 0 ∧ residue - coefficient * q - 6 ≠ 0

instance {m : ℕ} (residue coefficient q : ZMod m) :
    Decidable (Avoids residue coefficient q) :=
  inferInstanceAs (Decidable (q ≠ 0 ∧ q + 6 ≠ 0 ∧
    residue - coefficient * q ≠ 0 ∧ residue - coefficient * q - 6 ≠ 0))

private theorem two_even : Avoids (0 : ZMod 2) 1 1 := by decide
private theorem two_odd : Avoids (1 : ZMod 2) 2 1 := by decide
private theorem three_one : ∀ r : ZMod 3, ∃ q : ZMod 3, Avoids r 1 q := by decide
private theorem three_two : ∀ r : ZMod 3, ∃ q : ZMod 3, Avoids r 2 q := by decide

/-- For each target and each prime modulus, there is a residue for the
smaller prime that avoids divisibility of all four forms. -/
theorem locally_admissible (n m : ℕ) (hm : m.Prime) :
    ∃ q : ZMod m, Avoids (n : ZMod m) ((1 + n % 2 : ℕ) : ZMod m) q := by
  have hm4 : m ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hm)
  have hm2 := hm.two_le
  have hcases : m = 2 ∨ m = 3 ∨ 5 ≤ m := by omega
  have hc : 1 + n % 2 = 1 ∨ 1 + n % 2 = 2 := by omega
  rcases hcases with rfl | rfl | hlarge
  · rcases hc with h | h
    · have hmod : n % 2 = 0 := by omega
      have hcast : (n : ZMod 2) = 0 := by
        rw [← ZMod.natCast_mod n 2, hmod] <;> rfl
      exact ⟨1, by simpa only [hcast, h, Nat.cast_one] using two_even⟩
    · have hmod : n % 2 = 1 := by omega
      have hcast : (n : ZMod 2) = 1 := by
        rw [← ZMod.natCast_mod n 2, hmod] <;> rfl
      exact ⟨1, by simpa only [hcast, h, Nat.cast_ofNat] using two_odd⟩
  · rcases hc with h | h
    · simpa only [h, Nat.cast_one] using three_one (n : ZMod 3)
    · simpa only [h, Nat.cast_ofNat] using three_two (n : ZMod 3)
  · classical
    letI : Fact m.Prime := ⟨hm⟩
    letI : NeZero m := ⟨hm.ne_zero⟩
    let c : ℕ := 1 + n % 2
    have hc0 : (c : ZMod m) ≠ 0 := by
      intro hz
      have hd := (ZMod.natCast_eq_zero_iff c m).mp hz
      have hpos : 0 < c := by dsimp [c]; omega
      have hb := Nat.le_of_dvd hpos hd
      dsimp [c] at hb
      omega
    let a : ZMod m := (n : ZMod m) / (c : ZMod m)
    let b : ZMod m := ((n : ZMod m) - 6) / (c : ZMod m)
    let bad : Finset (ZMod m) := {0, -6, a, b}
    have hcard : bad.card ≤ 4 := by
      calc
        bad.card ≤ ({-6, a, b} : Finset (ZMod m)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({a, b} : Finset (ZMod m)).card + 1 + 1 :=
          Nat.add_le_add_right (Finset.card_insert_le _ _) _
        _ ≤ ({b} : Finset (ZMod m)).card + 1 + 1 + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) _) _
        _ = 4 := by simp
    have hlt : bad.card < (Finset.univ : Finset (ZMod m)).card := by
      rw [Finset.card_univ, ZMod.card]
      omega
    obtain ⟨q, _, hq⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hbad : q ≠ 0 ∧ q ≠ -6 ∧ q ≠ a ∧ q ≠ b := by
      simpa only [bad, Finset.mem_insert, Finset.mem_singleton, not_or] using hq
    obtain ⟨h0, h6, ha, hb⟩ := hbad
    refine ⟨q, h0, fun h => h6 ?_, fun h => ha ?_, fun h => hb ?_⟩
    · exact (eq_neg_iff_add_eq_zero).mpr h
    · apply (eq_div_iff hc0).mpr
      rw [mul_comm]
      exact (sub_eq_zero.mp h).symm
    · apply (eq_div_iff hc0).mpr
      linear_combination -h

end OMA.GapSixRepresentations
#print axioms OMA.GapSixRepresentations.locally_admissible

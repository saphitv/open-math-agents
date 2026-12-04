import Mathlib

namespace OMA.S_mo_452479
open Finset

/-- Count pairs (x,y) modulo p for which none of x, x−2y, x+2y vanishes. -/
def localCount (p : ℕ) [NeZero p] : ℕ :=
  ∑ x ∈ (univ : Finset (ZMod p)).erase 0,
    (univ.filter fun y : ZMod p => x - 2*y ≠ 0 ∧ x + 2*y ≠ 0).card

lemma localCount_two : localCount 2 = 2 := by decide

lemma localCount_odd (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    localCount p = (p - 1) * (p - 2) := by
  have htwo : (2 : ZMod p) ≠ 0 := by
    change ¬ ((2 : ℕ) : ZMod p) = 0
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  have fiber (x : ZMod p) (hx : x ≠ 0) :
      (univ.filter fun y : ZMod p => x - 2*y ≠ 0 ∧ x + 2*y ≠ 0).card = p-2 := by
    have distinct : -x / 2 ≠ x / 2 := by
      intro h
      have e : -x = x := (div_left_inj' htwo).mp h
      have : (2 : ZMod p) * x = 0 := by linear_combination -e
      exact hx ((mul_eq_zero.mp this).resolve_left htwo)
    have eqsets : (univ.filter fun y : ZMod p => x - 2*y ≠ 0 ∧ x + 2*y ≠ 0) =
        ((univ.erase (x / 2)).erase (-x / 2)) := by
      ext y
      have h₁ : x - 2*y = 0 ↔ y = x / 2 := by
        rw [eq_div_iff htwo]
        constructor <;> intro h <;> linear_combination -h
      have h₂ : x + 2*y = 0 ↔ y = -x / 2 := by
        rw [eq_div_iff htwo]
        constructor <;> intro h <;> linear_combination h
      simp [h₁, h₂, and_comm]
    rw [eqsets, card_erase_of_mem (by simpa using distinct), card_erase_of_mem (mem_univ _)]
    simp [Nat.sub_sub]
  unfold localCount
  calc
    _ = ∑ _x ∈ (univ : Finset (ZMod p)).erase 0, (p-2) :=
      sum_congr rfl fun x hx => fiber x (mem_erase.mp hx).1
    _ = _ := by simp [card_erase_of_mem]
#print axioms localCount_odd
end OMA.S_mo_452479

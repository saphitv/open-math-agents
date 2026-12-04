import Mathlib

namespace PrimePairBlock
open Finset

def window (lo hi : ℕ) := (Nat.primesLE hi).filter (lo < ·)

lemma window_card {lo hi : ℕ} (h : lo ≤ hi) :
    (window lo hi).card = Nat.primeCounting hi - Nat.primeCounting lo := by
  have he : window lo hi = Nat.primesLE hi \ Nat.primesLE lo := by
    ext t
    simp only [window, mem_filter, mem_sdiff, Nat.mem_primesLE]
    grind
  rw [he, card_sdiff_of_subset (Nat.primesLE_mono h), Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting]

/-- A prime-pair block using only two local prime lists; all absolute rank anchors cancel. -/
theorem block {x a b : ℕ} (hs : b * b ≤ x) :
    (∑ p ∈ window a b, (Nat.primeCounting (x / p) - Nat.primeCounting (p-1))) =
    ∑ q ∈ window a (x/(a+1)), ((window a b).filter (fun p => p ≤ q ∧ p*q ≤ x)).card := by
  let P := window a b
  let Q := window a (x/(a+1))
  have row (p : ℕ) (hp : p ∈ P) :
      Nat.primeCounting (x/p) - Nat.primeCounting (p-1) =
        (Q.filter (fun q => p ≤ q ∧ p*q ≤ x)).card := by
    obtain ⟨hpB, hap⟩ := mem_filter.mp hp
    obtain ⟨hpb, hpr⟩ := Nat.mem_primesLE.mp hpB
    have hp0 := hpr.pos
    have hpp : p ≤ x/p := (Nat.le_div_iff_mul_le hp0).mpr ((Nat.mul_le_mul hpb hpb).trans hs)
    rw [← window_card (show p-1 ≤ x/p by omega)]
    congr 1
    ext q
    simp only [Q, window, mem_filter, Nat.mem_primesLE]
    have hdiv : q ≤ x/p ↔ q*p ≤ x := Nat.le_div_iff_mul_le hp0
    have hdiv' : q ≤ x/(a+1) ↔ q*(a+1) ≤ x := Nat.le_div_iff_mul_le (Nat.zero_lt_succ a)
    constructor
    · rintro ⟨⟨hd, hq⟩, he⟩
      have hprod := hdiv.mp hd
      exact ⟨⟨⟨hdiv'.mpr ((Nat.mul_le_mul_left q hap).trans hprod), hq⟩, by omega⟩,
        by omega, by simpa [Nat.mul_comm] using hprod⟩
    · rintro ⟨⟨⟨_, hq⟩, _⟩, he, hm⟩
      exact ⟨⟨hdiv.mpr (by simpa [Nat.mul_comm] using hm), hq⟩, by omega⟩
  change (∑ p ∈ P, _) = ∑ q ∈ Q, _
  calc
    _ = ∑ p ∈ P, (Q.filter (fun q => p ≤ q ∧ p*q ≤ x)).card := sum_congr rfl row
    _ = _ := by simp only [card_filter]; exact sum_comm

end PrimePairBlock
#print axioms PrimePairBlock.block

import Mathlib
namespace GcdFourier
open Finset

theorem card_divisors_le_twice_sqrt (q : ℕ) : q.divisors.card ≤ 2 * q.sqrt := by
  let small := Icc 1 q.sqrt
  have cover : q.divisors ⊆ small ∪ small.image (fun k => q / k) := by
    intro d hd
    obtain ⟨k, hq⟩ := Nat.dvd_of_mem_divisors hd
    have hk : 0 < k := Nat.pos_of_ne_zero fun h => Nat.ne_zero_of_mem_divisors hd (by simp [hq, h])
    rcases Nat.le_sqrt_of_eq_mul hq with hdsmall | hksmall
    · exact mem_union_left _ (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, hdsmall⟩)
    · apply mem_union_right
      exact mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk, hksmall⟩, hq ▸ Nat.mul_div_cancel d hk⟩
  calc
    _ ≤ (small ∪ small.image (fun k => q / k)).card := card_le_card cover
    _ ≤ small.card + (small.image (fun k => q / k)).card := card_union_le _ _
    _ ≤ small.card + small.card := Nat.add_le_add_left card_image_le _
    _ = _ := by simp [small, two_mul]

end GcdFourier

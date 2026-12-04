import Mathlib

namespace GridCode

open Finset

/-- Boolean words in which consecutive positions cannot both be true. -/
def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | 1 => {[false], [true]}
  | n + 2 => (words (n + 1)).image (false :: ·) ∪
      (words n).image (fun l => true :: false :: l)

private theorem prefix_disjoint (s t : Finset (List Bool)) :
    Disjoint (s.image (false :: ·)) (t.image (fun l => true :: false :: l)) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, _, h⟩ := Finset.mem_image.mp hx'
  cases h

private theorem card_prefix (s t : Finset (List Bool)) :
    (s.image (false :: ·) ∪ t.image (fun l => true :: false :: l)).card = s.card + t.card := by
  rw [Finset.card_union_of_disjoint (prefix_disjoint s t)]
  rw [Finset.card_image_of_injective, Finset.card_image_of_injective] <;>
    intro a b h <;> simpa using h

theorem words_card (m : ℕ) : (words m).card = Nat.fib (m + 2) := by
  induction m using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih₀ ih₁ =>
    rw [words, card_prefix, ih₀, ih₁, Nat.fib_add_two (n := n + 2), Nat.add_comm]

private theorem map_range_succ (b : ℕ → Bool) (n : ℕ) :
    (List.range (n + 1)).map b = b 0 :: (List.range n).map (fun i => b (i + 1)) := by
  rw [List.range_succ_eq_map]
  simp [List.map_map, Function.comp_def]

theorem word_mem {b : ℕ → Bool} {m : ℕ}
    (h : ∀ i, i + 1 < m → b i = true → b (i + 1) = false) :
    (List.range m).map b ∈ words m := by
  induction m using Nat.twoStepInduction generalizing b with
  | zero => simp [words]
  | one => cases h₀ : b 0 <;> simp [words, h₀]
  | more n ih₀ ih₁ =>
    rw [map_range_succ, words, Finset.mem_union]
    cases h₀ : b 0 with
    | false =>
      left
      apply Finset.mem_image_of_mem
      apply ih₁
      intro i hi
      exact h (i + 1) (by omega)
    | true =>
      right
      have h₁ : b 1 = false := h 0 (by omega) h₀
      rw [map_range_succ]
      simp only [Nat.zero_add, h₁]
      apply Finset.mem_image_of_mem
      apply ih₀
      intro i hi
      exact h (i + 2) (by omega)

/-- A length-`m` word with `j` true entries is determined by choosing
`j` positions out of `m + 1 - j` after deleting the required gaps. -/
theorem words_weight_card (m j : ℕ) :
    ((words m).filter (fun l => l.count true = j)).card = (m + 1 - j).choose j := by
  induction m using Nat.twoStepInduction generalizing j with
  | zero =>
    cases j with
    | zero => decide
    | succ j =>
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp [words]
  | one =>
    cases j with
    | zero => decide
    | succ j =>
      cases j with
      | zero => decide
      | succ j =>
        rw [Nat.choose_eq_zero_of_lt (by omega)]
        simp [words]
  | more n ih₀ ih₁ =>
    rw [words, Finset.filter_union, Finset.filter_image, Finset.filter_image, card_prefix]
    cases j with
    | zero => simp [ih₁]
    | succ j =>
      simp only [List.count_cons_of_ne Bool.false_ne_true, List.count_cons_self,
        Nat.succ.injEq, ih₀, ih₁]
      by_cases hj : j ≤ n + 1
      · have htop : n + 2 + 1 - (j + 1) = (n + 1 - j) + 1 := by omega
        have hbot : n + 1 + 1 - (j + 1) = n + 1 - j := by omega
        rw [htop, hbot, Nat.choose_succ_succ', Nat.add_comm]
      · rw [Nat.choose_eq_zero_of_lt (n := n + 1 + 1 - (j + 1)) (by omega),
            Nat.choose_eq_zero_of_lt (n := n + 1 - j) (by omega),
            Nat.choose_eq_zero_of_lt (n := n + 2 + 1 - (j + 1)) (by omega)]

end GridCode

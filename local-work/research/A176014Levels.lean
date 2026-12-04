import OMAStatements.S_oeis_a176014

namespace CollatzLevels
open OMA.S_oeis_a176014
def oddParents (s : Finset ℕ) := s.filter (fun y => y % 6 = 4 ∧ y ≠ 4)
def level : ℕ → Finset ℕ
  | 0 => {1}
  | n + 1 => ((level n).image (fun y => 2*y)) ∪ ((oddParents (level n)).image (fun y => (y-1)/3))
def twos (n : ℕ) := ((level n).filter (fun y => y % 3 = 2)).card

theorem mem_level_succ (n x : ℕ) :
    x ∈ level (n+1) ↔ x ≠ 1 ∧ collatz x ∈ level n := by
  simp only [level, Finset.mem_union, Finset.mem_image, oddParents, Finset.mem_filter]
  constructor
  · rintro (⟨y, hy, rfl⟩ | ⟨y, ⟨hy, hmod, hne⟩, rfl⟩)
    · exact ⟨by omega, by simpa [collatz] using hy⟩
    · have hodd : (y-1)/3 % 2 ≠ 0 := by omega
      have heq : 3*((y-1)/3) + 1 = y := by omega
      exact ⟨by omega, by simpa [collatz, hodd, heq] using hy⟩
  · rintro ⟨hx, h⟩
    by_cases he : x % 2 = 0
    · exact Or.inl ⟨x/2, by simpa [collatz, he] using h, by omega⟩
    · exact Or.inr ⟨3*x+1, ⟨by simpa [collatz, he] using h, by omega, by omega⟩, by omega⟩

theorem mem_level_iff (n x : ℕ) :
    x ∈ level n ↔ 0 < x ∧ collatz^[n] x = 1 ∧ ∀ k < n, collatz^[k] x ≠ 1 := by
  induction n generalizing x with
  | zero =>
    simp [level]
    omega
  | succ n ih =>
    rw [mem_level_succ, ih, Function.iterate_succ_apply]
    constructor
    · rintro ⟨hne, hpos, hh, hfirst⟩
      have hx : 0 < x := by
        by_contra! hzero
        have : x = 0 := by omega
        simp [this, collatz] at hpos
      refine ⟨hx, hh, ?_⟩
      intro k hk
      cases k with
      | zero => exact hne
      | succ k => exact hfirst k (Nat.lt_of_succ_lt_succ hk)
    · rintro ⟨hx, hh, hfirst⟩
      have hpos : 0 < collatz x := by
        unfold collatz
        split <;> omega
      exact ⟨hfirst 0 (Nat.zero_lt_succ _), hpos, hh,
        fun k hk => hfirst (k+1) (Nat.succ_lt_succ hk)⟩

theorem one_not_mem (n : ℕ) : 1 ∉ level (n+1) :=
  fun h => ((mem_level_succ n 1).mp h).1 rfl

theorem pos_of_mem {n x : ℕ} (hx : x ∈ level n) : 0 < x :=
  ((mem_level_iff n x).mp hx).1

theorem count_eq (n : ℕ) : OMA.S_oeis_a176014.a n = (level n).card := by
  rw [a, ← Set.ncard_coe_finset]
  apply congrArg Set.ncard
  ext x
  exact (mem_level_iff n x).symm

theorem pow_two_mem (n : ℕ) : 2 ^ n ∈ level n := by
  induction n with
  | zero => simp [level]
  | succ n ih =>
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨2^n, ih, by rw [pow_succ, Nat.mul_comm]⟩

theorem count_pos (n : ℕ) : 0 < OMA.S_oeis_a176014.a n := by
  rw [count_eq, Finset.card_pos]
  exact ⟨2^n, pow_two_mem n⟩

end CollatzLevels

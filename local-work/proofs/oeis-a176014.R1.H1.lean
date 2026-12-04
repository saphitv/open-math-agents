import OMAReductions.R_oeis_a176014_R1

-- Exact Collatz first-hitting levels and their two-step recurrence.
-- Credit: @saphitv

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

theorem card_level_succ (n : ℕ) :
    (level (n+1)).card = (level n).card + (oddParents (level n)).card := by
  have hdisj : Disjoint ((level n).image (fun y => 2*y))
      ((oddParents (level n)).image (fun y => (y-1)/3)) := by
    apply Finset.disjoint_left.mpr
    intro z hzEven hzOdd
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hzEven
    obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hzOdd
    have hmod := (Finset.mem_filter.mp hv).2.1
    omega
  have hinj : Set.InjOn (fun y : ℕ => (y-1)/3) (↑(oddParents (level n)) : Set ℕ) := by
    intro u hu v hv heq
    have humod := (Finset.mem_filter.mp hu).2.1
    have hvmod := (Finset.mem_filter.mp hv).2.1
    dsimp at heq
    omega
  rw [level, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn hinj,
    Finset.card_image_of_injective _ (by intro x y h; dsimp at h; omega)]

theorem oddParents_level_succ (n : ℕ) (h2 : 2 ∉ level n) :
    oddParents (level (n+1)) = ((level n).filter (fun y => y % 3 = 2)).image (fun y => 2*y) := by
  ext z
  constructor
  · intro hz
    obtain ⟨hzlevel, hzmod, _⟩ := Finset.mem_filter.mp hz
    rw [level] at hzlevel
    rcases Finset.mem_union.mp hzlevel with heven | hodd
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp heven
      exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, by omega⟩, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hodd
      have hymod := (Finset.mem_filter.mp hy).2.1
      omega
  · intro hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hyl, hymod⟩ := Finset.mem_filter.mp hy
    have hy2 : y ≠ 2 := fun heq => h2 (heq ▸ hyl)
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, hyl, rfl⟩), by omega, by omega⟩

theorem card_level_add_two (n : ℕ) (h2 : 2 ∉ level n) :
    (level (n+2)).card = (level (n+1)).card + twos n := by
  rw [card_level_succ (n+1), oddParents_level_succ n h2,
    Finset.card_image_of_injective _ (by intro x y h; dsimp at h; omega)]
  rfl

theorem twos_eq (n : ℕ) :
    twos n = Set.ncard {m : ℕ | (0 < m ∧ collatz^[n] m = 1 ∧
      ∀ k < n, collatz^[k] m ≠ 1) ∧ m % 3 = 2} := by
  rw [twos, ← Set.ncard_coe_finset]
  apply congrArg Set.ncard
  ext m
  simp [mem_level_iff]

theorem two_not_mem {n : ℕ} (hn : 2 ≤ n) : 2 ∉ level n := by
  intro hm
  exact ((mem_level_iff n 2).mp hm).2.2 1 (by omega) (by decide)

end CollatzLevels

open CollatzLevels OMA.S_oeis_a176014

theorem OMA.solution : OMA.R_oeis_a176014_R1.H1 := by
  constructor
  · intro n
    refine ⟨count_pos n, ?_⟩
    rw [count_eq n, count_eq (n+1), card_level_succ]
    omega
  · intro n hn
    rw [count_eq (n+2), count_eq (n+1), card_level_add_two n (two_not_mem hn), twos_eq]

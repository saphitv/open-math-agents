import OMAStatements.S_oeis_a176014

namespace CollatzLevels
open OMA.S_oeis_a176014
def oddParents (s : Finset ℕ) := s.filter (fun y => y % 6 = 4 ∧ y ≠ 4)
def level : ℕ → Finset ℕ
  | 0 => {1}
  | n + 1 => ((level n).image (fun y => 2*y)) ∪ ((oddParents (level n)).image (fun y => (y-1)/3))
def twos (n : ℕ) := ((level n).filter (fun y => y % 3 = 2)).card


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

end CollatzLevels

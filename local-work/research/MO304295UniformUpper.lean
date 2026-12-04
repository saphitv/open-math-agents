import Mathlib
namespace APPacking
open Finset

def ap (a d t : ℕ) : Finset ℕ := (range t).image (fun j => a+j*d)

def IsBlock (t : ℕ) (b : Finset ℕ) : Prop :=
  ∃ a d l : ℕ, 0 < d ∧ t ≤ l ∧ b = ap a d l

def Valid (n t : ℕ) (P : Finset (Finset ℕ)) : Prop :=
  (P : Set (Finset ℕ)).PairwiseDisjoint id ∧ P.biUnion id = range n ∧ ∀ b ∈ P, IsBlock t b

noncomputable def partitions (n t : ℕ) : Finset (Finset (Finset ℕ)) := by
  classical
  exact ((range n).powerset.powerset).filter (Valid n t)

theorem mem_partitions {n t : ℕ} {P : Finset (Finset ℕ)} :
    P ∈ partitions n t ↔ Valid n t P := by
  classical
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro h
    refine mem_filter.mpr ⟨mem_powerset.mpr (fun b hb => mem_powerset.mpr ?_),h⟩
    intro x hx
    rw [← h.2.1]
    exact mem_biUnion.mpr ⟨b,hb,hx⟩

private theorem uniform_geometric_bound (a r : ℕ) :
    (∑ j ∈ range (r + 1), a ^ j) ≤ (a + 1) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ', pow_succ (a + 1)]
    simp only [pow_succ a, ← sum_mul, pow_zero]
    have h : 0 < (a + 1) ^ r := by positivity
    nlinarith [Nat.mul_le_mul_right a ih]

theorem partitions_uniform_upper {n t : ℕ} (ht : 2 ≤ t) :
    (partitions n t).card ≤ ((n + 1) ^ 3 + 1) ^ (n / t) := by
  classical
  let Triple := Fin (n + 1) × Fin (n + 1) × Fin (n + 1)
  let block (c : Triple) := ap c.1.val c.2.1.val c.2.2.val
  let alphabet := univ.image block
  have size : alphabet.card ≤ (n + 1) ^ 3 := by
    calc
      alphabet.card ≤ (univ : Finset Triple).card := card_image_le
      _ = (n + 1) ^ 3 := by simp [Triple]; ring
  have bounded {P : Finset (Finset ℕ)} (hP : Valid n t P) {b : Finset ℕ} (hb : b ∈ P) :
      b ∈ alphabet ∧ t ≤ b.card := by
    have hsub : b ⊆ range n := by
      intro x hx
      rw [← hP.2.1]
      exact mem_biUnion.mpr ⟨b, hb, hx⟩
    obtain ⟨a, d, l, hd, hl, rfl⟩ := hP.2.2 b hb
    have hcard : (ap a d l).card = l := by
      unfold ap
      rw [card_image_of_injective _ (fun _ _ h =>
        Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)), card_range]
    have hlen := card_le_card hsub
    rw [hcard, card_range] at hlen
    have had : a + d ∈ ap a d l :=
      mem_image.mpr ⟨1, mem_range.mpr (by omega), by simp⟩
    have hadd := mem_range.mp (hsub had)
    refine ⟨mem_image.mpr ⟨(⟨a, by omega⟩, ⟨d, by omega⟩, ⟨l, by omega⟩), mem_univ _, rfl⟩, ?_⟩
    simpa [hcard] using hl
  have hsubsets : partitions n t ⊆ (range (n / t + 1)).biUnion (fun j => alphabet.powersetCard j) := by
    intro P hP
    have hv := mem_partitions.mp hP
    have hsize : P.card ≤ n / t := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < t)).mpr
      calc
        P.card * t = ∑ _b ∈ P, t := by simp
        _ ≤ ∑ b ∈ P, b.card := sum_le_sum (fun b hb => (bounded hv hb).2)
        _ = (P.biUnion id).card := (card_biUnion hv.1).symm
        _ = n := by rw [hv.2.1, card_range]
    exact mem_biUnion.mpr ⟨P.card, mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨fun b hb => (bounded hv hb).1, rfl⟩⟩
  calc
    (partitions n t).card ≤ _ := card_le_card hsubsets
    _ ≤ ∑ j ∈ range (n / t + 1), (alphabet.powersetCard j).card := card_biUnion_le
    _ ≤ ∑ j ∈ range (n / t + 1), ((n + 1) ^ 3) ^ j := by
      apply sum_le_sum
      intro j hj
      rw [card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left size j)
    _ ≤ ((n + 1) ^ 3 + 1) ^ (n / t) := uniform_geometric_bound _ _

end APPacking

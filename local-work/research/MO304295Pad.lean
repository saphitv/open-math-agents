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

theorem partitions_pad {s n t : ℕ} (ht : 0 < t) (hn : s+t ≤ n) :
    (partitions s t).card ≤ (partitions n t).card := by
  classical
  let tail := Ico s n
  have tail_block : IsBlock t tail := by
    refine ⟨s, 1, n-s, by decide, by omega, ?_⟩
    ext x
    simp only [tail, mem_Ico, ap, mem_image, mem_range, Nat.mul_one]
    constructor
    · intro hx
      exact ⟨x-s, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  have below {P : Finset (Finset ℕ)} (h : Valid s t P) {b x} (hb : b ∈ P) (hx : x ∈ b) :
      x < s := by
    apply mem_range.mp
    rw [← h.2.1]
    exact mem_biUnion.mpr ⟨b, hb, hx⟩
  have fresh {P : Finset (Finset ℕ)} (hP : P ∈ partitions s t) : tail ∉ P := by
    intro hb
    have hs : s ∈ tail := mem_Ico.mpr ⟨le_rfl, by omega⟩
    exact (lt_irrefl s) (below (mem_partitions.mp hP) hb hs)
  apply card_le_card_of_injOn (insert tail)
  · intro P hP
    have h := mem_partitions.mp hP
    apply mem_partitions.mpr
    refine ⟨?_, ?_, ?_⟩
    · rw [coe_insert]
      apply h.1.insert
      intro b hb _
      apply Finset.disjoint_left.mpr
      intro x hx hxb
      exact (not_lt_of_ge (mem_Ico.mp hx).1) (below h hb hxb)
    · rw [biUnion_insert, h.2.1]
      ext x
      simp only [id_eq, mem_union, tail, mem_Ico, mem_range]
      omega
    · intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · exact tail_block
      · exact h.2.2 b hb
  · intro P hP Q hQ hPQ
    simpa only [erase_insert (fresh hP), erase_insert (fresh hQ)] using
      congrArg (fun R : Finset (Finset ℕ) => R.erase tail) hPQ

end APPacking

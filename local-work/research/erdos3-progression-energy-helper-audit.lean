import Mathlib

namespace OMA.Erdos3FactorPruning

open Finset

/-- Discarding short pieces and pieces where the factor is not constant loses at
most the size of the exceptional set plus the length budget for short pieces. -/
theorem exists_long_constant_pieces {ι α : Type*} [DecidableEq α]
    (S : Finset α) (P : Finset ι) (piece : ι → Finset α) (g : α → ℝ)
    (B : Finset α) (m : ℕ) (hcover : P.biUnion piece = S)
    (hpair : (P : Set ι).PairwiseDisjoint piece)
    (hboundary : ∀ p ∈ P, (¬ ∀ x ∈ piece p, ∀ y ∈ piece p, g x = g y) →
      piece p ⊆ B) :
    ∃ Q : Finset ι, Q ⊆ P ∧ (Q : Set ι).PairwiseDisjoint piece ∧
      Q.biUnion piece ⊆ S ∧
      (S \ Q.biUnion piece).card ≤ B.card + P.card * m ∧
      ∀ p ∈ Q, m ≤ (piece p).card ∧ ∀ x ∈ piece p, ∀ y ∈ piece p, g x = g y := by
  classical
  let Q := P.filter fun p => m ≤ (piece p).card ∧ ∀ x ∈ piece p, ∀ y ∈ piece p, g x = g y
  let T := P.filter fun p => (piece p).card < m
  have hQ : Q ⊆ P := filter_subset _ _
  refine ⟨Q, hQ, ?_, ?_, ?_, fun p hp => (mem_filter.mp hp).2⟩
  · intro p hp q hq hpq
    exact hpair (hQ hp) (hQ hq) hpq
  · intro x hx
    obtain ⟨p, hp, hx⟩ := mem_biUnion.mp hx
    rw [← hcover]
    exact mem_biUnion.mpr ⟨p, hQ hp, hx⟩
  have hdiscard : S \ Q.biUnion piece ⊆ B ∪ T.biUnion piece := by
    intro x hx
    obtain ⟨hxS, hxQ⟩ := mem_sdiff.mp hx
    rw [← hcover] at hxS
    obtain ⟨p, hp, hx⟩ := mem_biUnion.mp hxS
    by_cases hshort : (piece p).card < m
    · exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hp, hshort⟩, hx⟩))
    · have hcross : ¬ ∀ x ∈ piece p, ∀ y ∈ piece p, g x = g y := by
        intro hconstant
        exact hxQ (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hp, le_of_not_gt hshort, hconstant⟩, hx⟩)
      exact mem_union.mpr (Or.inl (hboundary p hp hcross hx))
  have hshortCard : (T.biUnion piece).card ≤ P.card * m := by
    calc
      _ ≤ ∑ p ∈ T, (piece p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ T, m := sum_le_sum fun _ hp => (mem_filter.mp hp).2.le
      _ = T.card * m := by simp
      _ ≤ P.card * m := Nat.mul_le_mul_right m (card_le_card (filter_subset _ _))
  exact (card_le_card hdiscard).trans ((card_union_le _ _).trans (Nat.add_le_add_left hshortCard _))

/-- If real-valued partition coordinates oscillate by at most `ε` on each
piece, the points of any piece crossing a threshold lie within `ε` of that
threshold. This bounds how much the partition loses when pruned to long
pieces contained in factor fibres. -/
theorem exists_long_constant_pieces_of_oscillation {ι α τ : Type*} [DecidableEq α]
    (S : Finset α) (P : Finset ι) (piece : ι → Finset α) (g : α → ℝ)
    (J : Finset τ) (u : τ → α → ℝ) (threshold : τ → ℝ) (ε : ℝ) (m : ℕ)
    (hcover : P.biUnion piece = S) (hpair : (P : Set ι).PairwiseDisjoint piece)
    (hfactor : ∀ x y, (∀ j ∈ J, u j x < threshold j ↔ u j y < threshold j) → g x = g y)
    (hosc : ∀ p ∈ P, ∀ j ∈ J, ∀ x ∈ piece p, ∀ y ∈ piece p, |u j x - u j y| ≤ ε) :
    ∃ Q : Finset ι, Q ⊆ P ∧ (Q : Set ι).PairwiseDisjoint piece ∧ Q.biUnion piece ⊆ S ∧
      (S \ Q.biUnion piece).card ≤
        (∑ j ∈ J, (S.filter fun z => |u j z - threshold j| ≤ ε).card) + P.card * m ∧
      ∀ p ∈ Q, m ≤ (piece p).card ∧ ∀ x ∈ piece p, ∀ y ∈ piece p, g x = g y := by
  classical
  let near (j : τ) : Finset α := S.filter fun z => |u j z - threshold j| ≤ ε
  let B := J.biUnion near
  have hboundary (p : ι) (hp : p ∈ P)
      (hcross : ¬ ∀ x ∈ piece p, ∀ y ∈ piece p, g x = g y) : piece p ⊆ B := by
    intro z hz
    have hzS : z ∈ S := hcover ▸ mem_biUnion.mpr ⟨p, hp, hz⟩
    by_contra hzB
    apply hcross
    intro x hx y hy
    apply hfactor x y
    intro j hj
    have noCross {a b : α} (ha : a ∈ piece p) (hb : b ∈ piece p)
        (halt : u j a < threshold j) (hbnlt : ¬ u j b < threshold j) : False := by
      apply hzB
      refine mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hzS, abs_le.mpr ⟨?_, ?_⟩⟩⟩
      · have hzb := (abs_le.mp (hosc p hp j hj z hz b hb)).1
        linarith [le_of_not_gt hbnlt]
      · have hza := (abs_le.mp (hosc p hp j hj z hz a ha)).2
        linarith
    constructor
    · intro h
      exact by_contra fun hh => noCross hx hy h hh
    · intro h
      exact by_contra fun hh => noCross hy hx h hh
  obtain ⟨Q, hQ, hQpair, hQS, hloss, hlong⟩ :=
    exists_long_constant_pieces S P piece g B m hcover hpair hboundary
  exact ⟨Q, hQ, hQpair, hQS, hloss.trans (Nat.add_le_add_right card_biUnion_le _), hlong⟩

end OMA.Erdos3FactorPruning

#print axioms OMA.Erdos3FactorPruning.exists_long_constant_pieces

#print axioms OMA.Erdos3FactorPruning.exists_long_constant_pieces_of_oscillation

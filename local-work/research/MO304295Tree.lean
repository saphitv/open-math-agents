import Mathlib

namespace APPacking

open Finset

def paths (next : ℕ → List ℕ → Finset ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | i + 1 => (paths next i).biUnion (fun l => (next i l).image (fun d => d :: l))

theorem path_succ_iff (next : ℕ → List ℕ → Finset ℕ) (i : ℕ) (l : List ℕ) :
    l ∈ paths next (i + 1) ↔ ∃ a ∈ paths next i, ∃ d ∈ next i a, l = d :: a := by
  simp only [paths, mem_biUnion, mem_image, eq_comm]

theorem length_of_path (next : ℕ → List ℕ → Finset ℕ) (i : ℕ) (l : List ℕ)
    (hl : l ∈ paths next i) : l.length = i := by
  induction i generalizing l with
  | zero =>
    simpa [paths] using hl
  | succ i ih =>
    obtain ⟨a, ha, d, _, rfl⟩ := (path_succ_iff next i l).mp hl
    simp [ih a ha]

theorem paths_card_lower (next : ℕ → List ℕ → Finset ℕ) (r k : ℕ)
    (hnext : ∀ i < k, ∀ l ∈ paths next i, r ≤ (next i l).card) :
    r ^ k ≤ (paths next k).card := by
  induction k with
  | zero => simp [paths]
  | succ k ih =>
    have hprev := ih (fun i hi => hnext i (by omega))
    have hdisj : (↑(paths next k) : Set (List ℕ)).PairwiseDisjoint
        (fun l => (next k l).image (fun d => d :: l)) := by
      intro l _ a _ hne
      apply Finset.disjoint_left.mpr
      intro x hx hxa
      obtain ⟨d, _, rfl⟩ := mem_image.mp hx
      obtain ⟨e, _, he⟩ := mem_image.mp hxa
      exact hne (List.cons.inj he).2.symm
    calc
      r ^ (k + 1) = r ^ k * r := pow_succ _ _
      _ ≤ (paths next k).card * r := Nat.mul_le_mul_right r hprev
      _ = ∑ _l ∈ paths next k, r := by simp
      _ ≤ ∑ l ∈ paths next k, (next k l).card :=
        Finset.sum_le_sum (hnext k (by omega))
      _ = (paths next (k + 1)).card := by
        rw [paths, card_biUnion hdisj]
        apply Finset.sum_congr rfl
        intro l hl
        symm
        exact card_image_of_injective _ (fun _ _ h => (List.cons.inj h).1)

end APPacking

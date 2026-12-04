import OMAStatements.S_mo_510979
import Mathlib

namespace BoxTradeCounts

open OMA.S_mo_510979

def hits {n : ℕ} (i : Fin n) (w : List (Fin n × Fin n)) : ℕ :=
  w.countP (fun p => decide (p.1 = i ∨ p.2 = i))

private def arrivals {n : ℕ} (i : Fin n) (state : Fin n → Fin n) :
    List (Fin n × Fin n) → List (Fin n)
  | [] => []
  | p :: w =>
    let next := fun j => state (Equiv.swap p.1 p.2 j)
    if p.1 = i ∨ p.2 = i then next i :: arrivals i next w else arrivals i next w

private lemma length_arrivals {n : ℕ} (i : Fin n) (state : Fin n → Fin n)
    (w : List (Fin n × Fin n)) : (arrivals i state w).length = hits i w := by
  induction w generalizing state with
  | nil => rfl
  | cons p w ih =>
    by_cases h : p.1 = i ∨ p.2 = i <;>
      simp [arrivals, h, ih, hits, Nat.add_comm]

private lemma token_recorded {n : ℕ} (i : Fin n) (state : Fin n → Fin n)
    (w : List (Fin n × Fin n)) (t : ℕ) :
    let tok := ((w.take t).foldl (fun s p j => s (Equiv.swap p.1 p.2 j)) state) i
    tok = state i ∨ tok ∈ arrivals i state w := by
  induction w generalizing state t with
  | nil => simp
  | cons p w ih =>
    cases t with
    | zero => simp
    | succ t =>
      let next := fun j => state (Equiv.swap p.1 p.2 j)
      dsimp only [List.take_succ_cons, List.foldl_cons]
      rcases ih next t with hold | htail
      · rw [hold]
        by_cases h : p.1 = i ∨ p.2 = i
        · exact Or.inr (by simp [arrivals, h, next])
        · have h₁ : i ≠ p.1 := fun e => h (Or.inl e.symm)
          have h₂ : i ≠ p.2 := fun e => h (Or.inr e.symm)
          exact Or.inl (by simp [next, Equiv.swap_apply_of_ne_of_ne h₁ h₂])
      · right
        by_cases h : p.1 = i ∨ p.2 = i
        · simpa only [arrivals, if_pos h] using List.mem_cons_of_mem (next i) htail
        · simpa [arrivals, h, next] using htail

theorem hits_min {n : ℕ} (w : List (Fin n × Fin n)) (hw : Complete w) (i : Fin n) :
    n - 1 ≤ hits i w := by
  have cover : (Finset.univ : Finset (Fin n)) ⊆ (i :: arrivals i id w).toFinset := by
    intro j _
    obtain ⟨t, ht⟩ := hw.2 i j
    rcases token_recorded i id w t.val with h | h
    · change tokenAt w t.val i = i at h
      simp [← ht, h]
    · change tokenAt w t.val i ∈ arrivals i id w at h
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem i (ht ▸ h))
  have bound := (Finset.card_le_card cover).trans (List.toFinset_card_le _)
  simp only [Finset.card_univ, Fintype.card_fin, List.length_cons, length_arrivals] at bound
  omega

end BoxTradeCounts

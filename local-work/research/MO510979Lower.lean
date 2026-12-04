import Mathlib

namespace OMA.S_mo_510979

/-- The token in box `i` after performing the swaps in the first `t` positions. -/
def tokenAt {n : ℕ} (trades : List (Fin n × Fin n)) (t : ℕ) (i : Fin n) : Fin n :=
  ((trades.take t).foldl (fun state p j => state (Equiv.swap p.1 p.2 j)) id) i

/-- Every ordered box/token pair occurs, allowing the initial and the final states. -/
def Complete {n : ℕ} (trades : List (Fin n × Fin n)) : Prop :=
  (∀ p ∈ trades, p.1 ≠ p.2) ∧
    ∀ i j : Fin n, ∃ t : Fin (trades.length + 1), tokenAt trades t.val i = j

namespace SwapVisits

/-- At each trade, record the new tokens in the two specified boxes. -/
private def arrivals {n : ℕ} (state : Fin n → Fin n) :
    List (Fin n × Fin n) → List (Fin n × Fin n)
  | [] => []
  | p :: w =>
    let next := fun j => state (Equiv.swap p.1 p.2 j)
    (p.1, next p.1) :: (p.2, next p.2) :: arrivals next w

private lemma length_arrivals {n : ℕ} (state : Fin n → Fin n) (w : List (Fin n × Fin n)) :
    (arrivals state w).length = 2 * w.length := by
  induction w generalizing state with
  | nil => simp [arrivals]
  | cons p w ih => simp [arrivals, ih, Nat.mul_add]

private lemma visit_recorded {n : ℕ} (state : Fin n → Fin n) (w : List (Fin n × Fin n))
    (t : ℕ) (i : Fin n) :
    let tok := ((w.take t).foldl (fun s p j => s (Equiv.swap p.1 p.2 j)) state) i
    tok = state i ∨ (i, tok) ∈ arrivals state w := by
  induction w generalizing t state with
  | nil => simp
  | cons p w ih =>
    cases t with
    | zero => simp
    | succ t =>
      let next := fun j => state (Equiv.swap p.1 p.2 j)
      dsimp only [List.take_succ_cons, List.foldl_cons]
      change _ = state i ∨ (_, _) ∈ (p.1, next p.1) :: (p.2, next p.2) :: arrivals next w
      rcases ih next t with h | h
      · rw [h]
        by_cases h₁ : i = p.1
        · right
          simp [h₁]
        by_cases h₂ : i = p.2
        · right
          simp [h₂]
        · left
          simp [next, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
      · right
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem lower_bound {n : ℕ} (w : List (Fin n × Fin n)) (hw : Complete w) :
    n.choose 2 ≤ w.length := by
  classical
  let diagonal := (Finset.univ : Finset (Fin n)).image (fun i => (i, i))
  have cover : (Finset.univ : Finset (Fin n × Fin n)) ⊆ diagonal ∪ (arrivals id w).toFinset := by
    rintro ⟨i, j⟩ _
    obtain ⟨t, ht⟩ := hw.2 i j
    rcases visit_recorded id w t.val i with h | h
    · change tokenAt w t.val i = i at h
      rw [← ht, h]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · change (i, tokenAt w t.val i) ∈ arrivals id w at h
      exact Finset.mem_union_right _ (List.mem_toFinset.mpr (ht ▸ h))
  have bound : n * n ≤ n + 2 * w.length := by
    calc
      n * n = (Finset.univ : Finset (Fin n × Fin n)).card := by simp
      _ ≤ _ := Finset.card_le_card cover
      _ ≤ diagonal.card + (arrivals id w).toFinset.card := Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin n)).card + (arrivals id w).length :=
        Nat.add_le_add Finset.card_image_le (List.toFinset_card_le _)
      _ = n + 2 * w.length := by simp [length_arrivals]
  rw [Nat.choose_two_right, Nat.mul_sub_left_distrib, Nat.mul_one]
  omega

end SwapVisits
end OMA.S_mo_510979

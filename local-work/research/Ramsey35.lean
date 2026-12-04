import Mathlib

namespace Ramsey35

/-- Search for a pairwise related sublist of the given length. -/
def search {α : Type} (r : α → α → Bool) : ℕ → ℕ → List α → Bool
  | _, 0, _ => true
  | 0, _ + 1, _ => false
  | _ + 1, _ + 1, [] => false
  | fuel + 1, k + 1, x :: xs =>
      if xs.length < k then false
      else search r fuel k (xs.filter (r x)) || search r fuel (k + 1) xs

theorem search_complete {α : Type} {r : α → α → Bool} {fuel k : ℕ} {xs ys : List α}
    (hsub : List.Sublist ys xs) (hlen : ys.length = k) (hfuel : xs.length ≤ fuel)
    (hpair : ys.Pairwise (fun x y => r x y = true)) : search r fuel k xs = true := by
  induction fuel generalizing xs ys k with
  | zero =>
      have hz := hsub.length_le
      have hk : k = 0 := by omega
      simp [hk, search]
  | succ fuel ih =>
      cases k with
      | zero => simp [search]
      | succ k =>
          cases ys with
          | nil => simp at hlen
          | cons y ys =>
              cases xs with
              | nil => cases hsub
              | cons x xs =>
                  have hxs : xs.length ≤ fuel := by simpa using hfuel
                  have hsize := hsub.length_le
                  have hfit : ¬ xs.length < k := by simp at hsize hlen; omega
                  simp only [search, hfit, if_false, Bool.or_eq_true]
                  cases hsub with
                  | cons _ hsub => exact Or.inr (ih hsub hlen hxs hpair)
                  | cons_cons _ hsub =>
                      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hpair
                      have hkeep : ys.filter (r y) = ys := List.filter_eq_self.mpr hhead
                      exact Or.inl (ih (by simpa [hkeep] using hsub.filter (r y))
                        (by simpa using hlen) ((List.length_filter_le _ _).trans hxs) htail)

def graph : SimpleGraph (Fin 35) :=
  SimpleGraph.fromRel fun x y => y - x ∈ ([1, 7, 11, 16] : List (Fin 35))

instance : DecidableRel graph.Adj := fun x y => by
  unfold graph SimpleGraph.fromRel
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem checkClique : search (fun x y => decide (graph.Adj x y)) 35 3 (List.finRange 35) = false := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem checkIndep : search (fun x y => decide (¬ graph.Adj x y)) 35 9 (List.finRange 35) = false := by
  decide +kernel

lemma check_of_finset {n k : ℕ} {r : Fin n → Fin n → Bool} (s : Finset (Fin n))
    (hcard : s.card = k) (hpair : (s : Set (Fin n)).Pairwise (fun x y => r x y = true)) :
    search r n k (List.finRange n) = true := by
  let xs := (List.finRange n).filter (fun x => decide (x ∈ s))
  have hnodup : xs.Nodup := (List.nodup_finRange n).filter _
  have heq : xs.toFinset = s := by
    ext x
    simp [xs]
  have hlen : xs.length = k := by
    rwa [← List.toFinset_card_of_nodup hnodup, heq]
  exact search_complete List.filter_sublist hlen (by simp)
    (List.pairwise_of_coe_toFinset_pairwise (by simpa [heq] using hpair) hnodup)

/-- Kalbfleisch's 35-vertex cyclic graph has no triangle and no independent set of size nine. -/
theorem certificate : graph.CliqueFree 3 ∧ ∀ s, ¬ graph.IsNIndepSet 9 s := by
  constructor
  · intro s hs
    have h := check_of_finset (r := fun x y => decide (graph.Adj x y)) s hs.card_eq
      (hs.isClique.imp (fun _ _ h => decide_eq_true h))
    rw [checkClique] at h
    contradiction
  · intro s hs
    have h := check_of_finset (r := fun x y => decide (¬ graph.Adj x y)) s hs.card_eq
      (hs.isIndepSet.imp (fun _ _ h => decide_eq_true h))
    rw [checkIndep] at h
    contradiction

#print axioms certificate

end Ramsey35

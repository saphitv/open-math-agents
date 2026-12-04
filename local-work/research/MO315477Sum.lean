import Mathlib

namespace GridCode

def mark {α : Type*} (x : ℕ → α → Bool) : ℕ → α → Bool
  | 0, c => x 0 c
  | i+1, c => x (i+1) c && !(mark x i c)

theorem mark_implies {α : Type*} {x : ℕ → α → Bool} {i : ℕ} {c : α}
    (h : mark x i c = true) : x i c = true := by
  cases i with
  | zero => exact h
  | succ i => exact (Bool.and_eq_true_iff.mp h).1

theorem no_adjacent {α : Type*} (x : ℕ → α → Bool) (i : ℕ) (c : α)
    (h : mark x i c = true) : mark x (i+1) c = false := by
  simp [mark, h]

theorem mark_covers {α : Type*} {x : ℕ → α → Bool} {i : ℕ} {c : α}
    (h : x i c = true) :
    mark x i c = true ∨ ∃ j, j+1 = i ∧ mark x j c = true := by
  cases i with
  | zero => exact Or.inl h
  | succ i =>
    cases hm : mark x i c with
    | false => exact Or.inl (by simp [mark, h, hm])
    | true => exact Or.inr ⟨i, rfl, hm⟩

theorem recover {α : Type*} {m : ℕ} {x y : ℕ → α → Bool}
    (he : ∀ i < m, mark x i = mark y i)
    (hforced : ∀ i, i+1 < m → (∀ j ≤ i, x j = y j) →
      ∀ c, x i c = true → x (i+1) c = y (i+1) c) :
    ∀ i < m, x i = y i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero => exact he 0 hi
    | succ i =>
      funext c
      cases hm : mark x i c with
      | true =>
        exact hforced i hi (fun j hj => ih j (by omega) (by omega)) c (mark_implies hm)
      | false =>
        have hn : mark y i c = false := (congrFun (he i (by omega)) c).symm.trans hm
        have heq := congrFun (he (i+1) hi) c
        simpa [mark, hm, hn] using heq

def cells {α : Type*} [Fintype α] (m : ℕ) (x : ℕ → α → Bool) :
    Finset (Fin m × α) :=
  Finset.univ.filter fun p => x p.1.val p.2 = true

@[simp] theorem mem_cells {α : Type*} [Fintype α] {m : ℕ} {x : ℕ → α → Bool}
    {p : Fin m × α} : p ∈ cells m x ↔ x p.1.val p.2 = true := by
  simp [cells]

theorem marker_bounds {α : Type*} [Fintype α] (m : ℕ) (x : ℕ → α → Bool) :
    ((cells m x).card + 1) / 2 ≤ (cells m (mark x)).card ∧
      (cells m (mark x)).card ≤ (cells m x).card := by
  classical
  let below (p : Fin m × α) : Fin m × α :=
    if h : p.1.val + 1 < m then (⟨p.1.val + 1, h⟩, p.2) else p
  have cover : cells m x ⊆ cells m (mark x) ∪ (cells m (mark x)).image below := by
    intro p hp
    obtain hm | ⟨j, hj, hm⟩ := mark_covers (mem_cells.mp hp)
    · exact Finset.mem_union_left _ (mem_cells.mpr hm)
    · have hnext : j+1 < m := by rw [hj]; exact p.1.isLt
      let prev : Fin m × α := (⟨j, by omega⟩, p.2)
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨prev, mem_cells.mpr hm, ?_⟩
      simp only [below, prev, dif_pos hnext]
      exact Prod.ext (Fin.ext hj) rfl
  have hsize := calc
    (cells m x).card ≤ (cells m (mark x) ∪ (cells m (mark x)).image below).card :=
      Finset.card_le_card cover
    _ ≤ (cells m (mark x)).card + ((cells m (mark x)).image below).card :=
      Finset.card_union_le _ _
    _ ≤ (cells m (mark x)).card + (cells m (mark x)).card :=
      Nat.add_le_add_left Finset.card_image_le _
  exact ⟨by omega, Finset.card_le_card fun _ hp => mem_cells.mpr (mark_implies (mem_cells.mp hp))⟩

theorem cells_card_eq_sum {α : Type*} [Fintype α] (r : ℕ) (v : ℕ → α → Bool) :
    (cells r v).card = ∑ c : α, ((List.range r).map (fun i => v i c)).count true := by
  classical
  rw [cells, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro c _
  change (∑ i : Fin r, if v i.val c = true then 1 else 0) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => if v i c = true then 1 else 0)]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.count_append, ih]
    cases h : v r c <;> simp [h]

end GridCode

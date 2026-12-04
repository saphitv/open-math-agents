import OMAStatements.S_oeis_a036261

/-! Finite-prefix propagation and a second-column criterion for the Gilbreath array. -/

namespace OMA.GilbreathTail

open OMA.S_oeis_a036261 (gilbreath)

private theorem dist_one_iff (x : ℕ) : Nat.dist x 1 = 1 ↔ x = 0 ∨ x = 2 := by
  unfold Nat.dist
  omega

private theorem dist_zero_two {x y : ℕ} (hx : x = 0 ∨ x = 2) (hy : y = 0 ∨ y = 2) :
    Nat.dist x y = 0 ∨ Nat.dist x y = 2 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

/-- Odlyzko's finite-window criterion. A row starting with one, followed by
values in {0,2} through column L, certifies the heads of the next L rows. -/
theorem zero_two_window {r L : ℕ} (hhead : gilbreath r 0 = 1)
    (htail : ∀ j : ℕ, 0 < j → j ≤ L → gilbreath r j = 0 ∨ gilbreath r j = 2) :
    ∀ k : ℕ, k ≤ L → gilbreath (r + k) 0 = 1 ∧
      ∀ j : ℕ, 0 < j → j + k ≤ L → gilbreath (r + k) j = 0 ∨ gilbreath (r + k) j = 2 := by
  intro k
  induction k with
  | zero =>
    intro _
    simpa only [Nat.add_zero] using And.intro hhead htail
  | succ k ih =>
    intro hk
    obtain ⟨ha, hb⟩ := ih (by omega)
    constructor
    · change Nat.dist (gilbreath (r + k) 1) (gilbreath (r + k) 0) = 1
      rw [ha, dist_one_iff]
      exact hb 1 (by omega) (by omega)
    · intro j hj hkj
      change Nat.dist (gilbreath (r + k) (j + 1)) (gilbreath (r + k) j) = 0 ∨
        Nat.dist (gilbreath (r + k) (j + 1)) (gilbreath (r + k) j) = 2
      exact dist_zero_two (hb (j + 1) (by omega) (by omega)) (hb j hj (by omega))

private theorem prime_odd {j : ℕ} (hj : 0 < j) : Nat.nth Nat.Prime j % 2 = 1 := by
  have hp : Nat.Prime (Nat.nth Nat.Prime j) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
  have hlt : 2 < Nat.nth Nat.Prime j := by
    simpa only [Nat.nth_prime_zero_eq_two] using
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime hj)
  exact Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))

/-- Each positive row starts with an odd number and its remaining entries
are even. This conclusion does not require the conjecture. -/
theorem parity_rows (r : ℕ) : gilbreath (r + 1) 0 % 2 = 1 ∧
    ∀ j : ℕ, 0 < j → gilbreath (r + 1) j % 2 = 0 := by
  induction r with
  | zero =>
    constructor
    · change Nat.dist (Nat.nth Nat.Prime 1) (Nat.nth Nat.Prime 0) % 2 = 1
      simp [Nat.dist]
    · intro j hj
      have ha := prime_odd hj
      have hb := prime_odd (j := j + 1) (by omega)
      change Nat.dist (Nat.nth Nat.Prime (j + 1)) (Nat.nth Nat.Prime j) % 2 = 0
      unfold Nat.dist
      omega
  | succ r ih =>
    obtain ⟨ha, hb⟩ := ih
    constructor
    · have he := hb 1 (by omega)
      change Nat.dist (gilbreath (r + 1) 1) (gilbreath (r + 1) 0) % 2 = 1
      unfold Nat.dist
      omega
    · intro j hj
      have he := hb j hj
      have hf := hb (j + 1) (by omega)
      change Nat.dist (gilbreath (r + 1) (j + 1)) (gilbreath (r + 1) j) % 2 = 0
      unfold Nat.dist
      omega

/-- Once a positive row starts with one, the next starts with one exactly
when the second entry of that row is at most two. -/
theorem advance_iff_second_le_two {r : ℕ} (hr : 0 < r) (h : gilbreath r 0 = 1) :
    gilbreath (r + 1) 0 = 1 ↔ gilbreath r 1 ≤ 2 := by
  have he : gilbreath r 1 % 2 = 0 := by
    rw [← show r - 1 + 1 = r by omega]
    exact (parity_rows (r - 1)).2 1 (by omega)
  change Nat.dist (gilbreath r 1) (gilbreath r 0) = 1 ↔ _
  rw [h, dist_one_iff]
  omega

/-- Exact replacement for the open tail: check row 501 once, then bound the
second column by two in every row from 501 onward. -/
theorem tail_iff_second_column :
    (∀ n : ℕ, 500 ≤ n → gilbreath (n + 1) 0 = 1) ↔
      gilbreath 501 0 = 1 ∧ ∀ r : ℕ, 501 ≤ r → gilbreath r 1 ≤ 2 := by
  constructor
  · intro h
    refine ⟨h 500 (by omega), ?_⟩
    intro r hr
    have hprev : gilbreath r 0 = 1 := by
      rw [← show r - 1 + 1 = r by omega]
      exact h (r - 1) (by omega)
    exact (advance_iff_second_le_two (by omega) hprev).mp (h r (by omega))
  · rintro ⟨hbase, hsmall⟩
    have hfront (k : ℕ) : gilbreath (501 + k) 0 = 1 := by
      induction k with
      | zero => simpa only [Nat.add_zero] using hbase
      | succ k ih =>
        exact (advance_iff_second_le_two (by omega) ih).mpr (hsmall (501 + k) (by omega))
    intro n hn
    rw [show n + 1 = 501 + (n - 500) by omega]
    exact hfront (n - 500)

end OMA.GilbreathTail
#print axioms OMA.GilbreathTail.zero_two_window
#print axioms OMA.GilbreathTail.parity_rows
#print axioms OMA.GilbreathTail.advance_iff_second_le_two
#print axioms OMA.GilbreathTail.tail_iff_second_column

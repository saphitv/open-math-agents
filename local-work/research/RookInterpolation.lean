import Mathlib

namespace RookInterpolation

open Polynomial

/-- Proper colorings of a rectangular rook graph are arrays injective in each row and column. -/
def Coloring (n m q : ℕ) :=
  {f : Fin n → Fin m → Fin q //
    (∀ i, Function.Injective (f i)) ∧ (∀ j, Function.Injective (fun i => f i j))}

theorem card_coloring_zero {n m q : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hq : q < max n m) : Nat.card (Coloring n m q) = 0 := by
  have : IsEmpty (Coloring n m q) := ⟨fun c => by
    have hrow := Fintype.card_le_of_injective _ (c.property.1 ⟨0, hn⟩)
    have hcol := Fintype.card_le_of_injective _ (c.property.2 ⟨0, hm⟩)
    simp only [Fintype.card_fin] at hrow hcol
    exact (not_lt_of_ge (max_le hcol hrow)) hq⟩
  simp

/-- A candidate chromatic polynomial is uniquely determined by the positive-size samples
at colors `max n m` through `n*m-1`, together with the forced zeros and monicity. -/
theorem unique_fit {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {P Q : ℚ[X]}
    (hP : IsMonicOfDegree P (n * m)) (hQ : IsMonicOfDegree Q (n * m))
    (hPcount : ∀ q : ℕ, q < max n m →
      P.eval (q : ℚ) = (Nat.card (Coloring n m q) : ℚ))
    (hQzero : ∀ q : ℕ, q < max n m → Q.eval (q : ℚ) = 0)
    (hsamples : ∀ q : ℕ, max n m ≤ q → q < n * m → P.eval (q : ℚ) = Q.eval (q : ℚ)) :
    P = Q := by
  have hne : n * m ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hn hm)
  have hdeg := hP.natDegree_sub_lt hne hQ
  apply sub_eq_zero.mp
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero (P - Q)
    (f := fun i : Fin (n * m) => (i.val : ℚ)) ?_ ?_ ?_
  · intro i j h
    apply Fin.ext
    change (i.val : ℚ) = (j.val : ℚ) at h
    exact_mod_cast h
  · intro i
    rw [eval_sub, sub_eq_zero]
    by_cases hi : i.val < max n m
    · simpa only [hQzero i hi, card_coloring_zero hn hm hi, Nat.cast_zero] using hPcount i hi
    · exact hsamples i (Nat.le_of_not_gt hi) i.isLt
  · simpa using hdeg

/-- Reconstruct the monic polynomial by interpolating the remainder after removing its
leading monomial. The color count below the threshold can be supplied as zero. -/
theorem reconstruct {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {P : ℚ[X]}
    (hP : IsMonicOfDegree P (n * m))
    (hcount : ∀ q : ℕ, q < n * m → P.eval (q : ℚ) = (Nat.card (Coloring n m q) : ℚ)) :
    P = X ^ (n * m) + Lagrange.interpolate (Finset.range (n * m)) (fun q : ℕ => (q : ℚ))
      (fun q => (if q < max n m then 0 else (Nat.card (Coloring n m q) : ℚ)) -
        (q : ℚ) ^ (n * m)) := by
  have hlt := hP.natDegree_sub_X_pow (Nat.ne_of_gt (Nat.mul_pos hn hm))
  have hdeg : (P - X ^ (n * m)).degree < ↑((Finset.range (n * m)).card) := by
    rw [Finset.card_range]
    exact (degree_le_natDegree (p := P - X ^ (n * m))).trans_lt (by exact_mod_cast hlt)
  have hinj : Function.Injective (fun q : ℕ => (q : ℚ)) := by
    intro a b h
    change (a : ℚ) = (b : ℚ) at h
    exact_mod_cast h
  have hI := Lagrange.eq_interpolate_of_eval_eq
    (fun q : ℕ => (if q < max n m then 0 else (Nat.card (Coloring n m q) : ℚ)) -
      (q : ℚ) ^ (n * m)) hinj.injOn hdeg
  have hfit := hI (fun q hq => by
    rw [eval_sub, eval_pow, eval_X, hcount q (Finset.mem_range.mp hq)]
    by_cases h : q < max n m
    · simp [h, card_coloring_zero hn hm h]
    · simp [h])
  rw [← hfit]
  ring

#print axioms reconstruct
#print axioms card_coloring_zero
#print axioms unique_fit

end RookInterpolation

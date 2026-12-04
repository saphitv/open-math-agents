import Mathlib

namespace VdmParity

/-- Right multiplication by a nontrivial involution pairs equal summands. -/
theorem perm_sum_zero {R : Type*} [CommRing R] [CharP R 2] {n : ℕ}
    (τ : Equiv.Perm (Fin n)) (hne : τ ≠ 1) (hinv : τ * τ = 1)
    (f : Equiv.Perm (Fin n) → R) (hf : ∀ σ, f (σ * τ) = f σ) :
    ∑ σ, f σ = 0 := by
  refine Finset.sum_ninvolution (fun σ => σ * τ) ?_ ?_ (fun _ => Finset.mem_univ _) ?_
  · intro σ
    rw [hf σ, CharTwo.add_self_eq_zero]
  · exact fun _ _ heq => hne (mul_left_cancel (heq.trans (mul_one _).symm))
  · intro σ
    rw [mul_assoc, hinv, mul_one]

/-- Reindex the inner sum by each permutation, then return to root-first summation. -/
theorem sum_perm_reindex {R : Type*} [AddCommMonoid R] {n : ℕ}
    (g : Fin n → Equiv.Perm (Fin n) → R) :
    ∑ r : Fin n, ∑ σ : Equiv.Perm (Fin n), g r σ =
      ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n), g (σ j) σ := by
  calc
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ r : Fin n, g r σ := Finset.sum_comm
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n, g (σ j) σ :=
      Finset.sum_congr rfl (fun σ _ => (Equiv.sum_comp σ (fun r => g r σ)).symm)
    _ = _ := Finset.sum_comm

end VdmParity

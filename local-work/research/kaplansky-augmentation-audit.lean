import OMAReductions.R_Kaplansky_idempotent_conjecture_R1_H2_R1

/-! Bridge from direct-finiteness counterexamples to the exact augmentation target. -/

namespace OMA.KaplanskyAugmentation

/-- A one-sided inverse without the opposite inverse yields a nonzero
idempotent annihilated by every ring homomorphism to a commutative ring. -/
theorem one_sub_reverse_mul {R S : Type*} [Ring R] [CommRing S]
    (φ : R →+* S) {x y : R} (hxy : x * y = 1) (hyx : y * x ≠ 1) :
    IsIdempotentElem (1 - y * x) ∧ φ (1 - y * x) = 0 ∧ 1 - y * x ≠ 0 := by
  have he : IsIdempotentElem (y * x) := by
    show (y * x) * (y * x) = y * x
    calc
      (y * x) * (y * x) = y * (x * y) * x := by simp only [mul_assoc]
      _ = y * x := by rw [hxy, mul_one]
  have hφ : φ (y * x) = 1 := by
    rw [map_mul, mul_comm, ← map_mul, hxy, map_one]
  exact ⟨he.one_sub, by rw [map_sub, map_one, hφ, sub_self],
    fun hz => hyx ((sub_eq_zero.mp hz).symm)⟩

/-- The published direct-finiteness witnesses in positive characteristic
would refute precisely H2, including its unique-product exclusion. -/
theorem h2_false_of_one_sided_inverse (K : Type) [Field K] (hK : ¬ CharZero K)
    (G : Type) [Group G] (hG : Monoid.IsTorsionFree G)
    (x y : MonoidAlgebra K G) (hxy : x * y = 1) (hyx : y * x ≠ 1) :
    ¬ OMA.R_Kaplansky_idempotent_conjecture_R1_H2_R1.H2 := by
  intro h
  let φ : MonoidAlgebra K G →+* K :=
    MonoidAlgebra.lift K K G (1 : G →* K)
  obtain ⟨he, hφ, hne⟩ := one_sub_reverse_mul φ hxy hyx
  have hnotUP : ¬ UniqueProds G := by
    intro hUP
    letI : UniqueProds G := hUP
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp he with hzero | hone
    · exact hne hzero
    · rw [hone, map_one] at hφ
      exact one_ne_zero hφ
  exact hne (h K hK G hG hnotUP (1 - y * x) he hφ)

end OMA.KaplanskyAugmentation
#print axioms OMA.KaplanskyAugmentation.one_sub_reverse_mul
#print axioms OMA.KaplanskyAugmentation.h2_false_of_one_sided_inverse

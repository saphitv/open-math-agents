import Mathlib

open scoped BigOperators

namespace MO328391Interface

/-- Complex irreducible characters, indexed by their character functions. For finite groups
a complex representation is irreducible precisely when its normalized squared character norm is one. -/
def IrrChar (H : Type) [Group H] [Fintype H] :=
  { ψ : H → ℂ // (∃ V : FDRep ℂ H, V.character = ψ) ∧
    (∑ h : H, Complex.normSq (ψ h)) = Fintype.card H }

/-- Multiplicity of ψ in the character χ. -/
noncomputable def multiplicity {H : Type} [Group H] [Fintype H] (ψ χ : H → ℂ) : ℂ :=
  (∑ h : H, ψ h⁻¹ * χ h) / (Fintype.card H : ℂ)

/-- If χ has normalized squared norm at most three, its pairing with a norm-one
character cannot be two. The conclusion applies even to arbitrary functions with these bounds. -/
theorem multiplicity_ne_two {H : Type} [Group H] [Fintype H] (ψ χ : H → ℂ)
    (hψ : (∑ h : H, Complex.normSq (ψ h)) = Fintype.card H)
    (hχ : (∑ h : H, Complex.normSq (χ h)) ≤ 3 * (Fintype.card H : ℝ)) :
    multiplicity ψ χ ≠ 2 := by
  intro h
  have hcard : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcardC : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum := (div_eq_iff hcardC).mp h
  have hnorm : 2 * (Fintype.card H : ℝ) ≤ ∑ g : H, ‖ψ g⁻¹‖ * ‖χ g‖ := by
    have htri := norm_sum_le (Finset.univ : Finset H) (fun g => ψ g⁻¹ * χ g)
    rw [hsum] at htri
    simpa [norm_mul] using htri
  have hinv : (∑ g : H, Complex.normSq (ψ g⁻¹)) = ∑ g : H, Complex.normSq (ψ g) :=
    Equiv.sum_comp (Equiv.inv H) (fun g => Complex.normSq (ψ g))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset H)
    (fun g => ‖ψ g⁻¹‖) (fun g => ‖χ g‖)
  simp only [← Complex.normSq_eq_norm_sq, hinv, hψ] at hcs
  have hsq := mul_self_le_mul_self (by positivity : 0 ≤ 2 * (Fintype.card H : ℝ)) hnorm
  nlinarith [mul_le_mul_of_nonneg_left hχ hcard.le, sq_pos_of_pos hcard]

end MO328391Interface
#print axioms MO328391Interface.multiplicity_ne_two

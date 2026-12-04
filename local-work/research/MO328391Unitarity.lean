import Mathlib

open Matrix
open scoped Matrix ComplexOrder ComplexConjugate
namespace MO328391Interface

/-- Unitarize a finite group action by averaging the ordinary Gram matrices. -/
theorem trace_inv_eq_conj {H ι : Type} [Group H] [Fintype H] [Fintype ι] [DecidableEq ι]
    (A : H →* Matrix ι ι ℂ) (g : H) :
    (A g⁻¹).trace = star (A g).trace := by
  classical
  let P (h : H) : Matrix ι ι ℂ := (A h)ᴴ * A h
  let S := ∑ h : H, P h
  have pos : S.PosDef := by
    change (∑ h : H, P h).PosDef
    rw [← Finset.add_sum_erase Finset.univ P (Finset.mem_univ 1)]
    apply Matrix.PosDef.add_posSemidef
    · simpa [P] using (Matrix.PosDef.one : (1 : Matrix ι ι ℂ).PosDef)
    · exact Matrix.posSemidef_sum _ fun h _ => Matrix.posSemidef_conjTranspose_mul_self _
  have invS : (A g)ᴴ * S * A g = S := by
    change (A g)ᴴ * (∑ h : H, P h) * A g = ∑ h : H, P h
    rw [Finset.mul_sum, Finset.sum_mul, ← Equiv.sum_comp (Equiv.mulRight g) P]
    apply Finset.sum_congr rfl
    intro h _
    simp [P, Matrix.conjTranspose_mul, mul_assoc]
  have eq : (A g)ᴴ * S = S * A g⁻¹ := by
    have he := congrArg (fun M => M * A g⁻¹) invS
    simpa only [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] using he
  obtain ⟨u, hu⟩ := pos.isUnit
  rw [← hu] at eq
  calc
    _ = (((u : Matrix ι ι ℂ) * A g⁻¹) * (↑u⁻¹ : Matrix ι ι ℂ)).trace :=
      (Matrix.trace_units_conj u _).symm
    _ = _ := by rw [← eq, mul_assoc, u.mul_inv, mul_one, Matrix.trace_conjTranspose]

theorem char_inv_eq_conj {H : Type} [Group H] [Fintype H] (V : FDRep ℂ H) (g : H) :
    V.character g⁻¹ = star (V.character g) := by
  classical
  let b := Module.finBasis ℂ V
  let A := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp V.ρ
  have h := trace_inv_eq_conj A g
  have hA (x : H) : A x = LinearMap.toMatrix b b (V.ρ x) := by
    ext i j
    change LinearMap.toMatrixAlgEquiv b (V.ρ x) i j = _
    rw [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]
  simpa only [hA, FDRep.character, LinearMap.trace_eq_matrix_trace ℂ b] using h

theorem simple_iff_character_norm {H : Type} [Group H] [Fintype H] (V : FDRep ℂ H) :
    CategoryTheory.Simple V ↔ (∑ g : H, Complex.normSq (V.character g)) = Fintype.card H := by
  rw [FDRep.simple_iff_char_is_norm_one]
  have eq (g : H) : V.character g * V.character g⁻¹ =
      (Complex.normSq (V.character g) : ℂ) := by
    rw [char_inv_eq_conj, Complex.normSq_eq_conj_mul_self, mul_comm]
    rfl
  simp only [eq, ← Complex.ofReal_sum, Nat.card_eq_fintype_card]
  norm_cast

end MO328391Interface
#print axioms MO328391Interface.simple_iff_character_norm

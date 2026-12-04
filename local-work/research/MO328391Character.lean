import Mathlib

namespace MO328391Character
open CategoryTheory CategoryTheory.MonoidalCategory

abbrev G := alternatingGroup (Fin 4)

/-- The action on the four vertices, with the constant summand removed. -/
def chi (g : G) : ℤ :=
  ((Finset.univ.filter (fun i : Fin 4 => g.val i = i)).card : ℤ) - 1

/-- The integral matrix on the basis e₀-e₃, e₁-e₃, e₂-e₃. -/
def mat (g : G) : Matrix (Fin 3) (Fin 3) ℤ := fun i j =>
  (if g.val j.castSucc = i.castSucc then 1 else 0) -
    (if g.val 3 = i.castSucc then 1 else 0)

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

theorem card_group : Nat.card G = 12 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem trace_mat : ∀ g : G, (mat g).trace = chi g := by decide +kernel

theorem sum_square : (∑ g : G, chi g * chi g⁻¹) = 12 := by decide +kernel

theorem sum_cube : (∑ g : G, chi g * chi g * chi g⁻¹) = 24 := by decide +kernel

private def intRep : G →* Matrix (Fin 3) (Fin 3) ℤ where
  toFun := mat
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

/-- Complexification of the integral action in the difference basis. -/
noncomputable def rho : Representation ℂ G (Fin 3 → ℂ) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp
    ((Int.castRingHom ℂ).mapMatrix.toMonoidHom.comp intRep)

noncomputable def tetra : FDRep ℂ G := FDRep.of rho

theorem character (g : G) : tetra.character g = (chi g : ℂ) := by
  change LinearMap.trace ℂ (Fin 3 → ℂ)
    (((Int.castRingHom ℂ).mapMatrix (mat g)).toLin') = (chi g : ℂ)
  rw [Matrix.trace_toLin'_eq, ← trace_mat]
  simp [Matrix.trace, Matrix.diag, RingHom.mapMatrix_apply]

private noncomputable instance : Invertible (Nat.card G : ℂ) :=
  invertibleOfNonzero (by rw [card_group]; norm_num)

theorem tetra_simple : Simple tetra := by
  apply (FDRep.simple_iff_end_is_rank_one tetra).mpr
  have h := FDRep.scalar_product_char_eq_finrank_equivariant tetra tetra
  simp only [character, ← Int.cast_mul, ← Int.cast_sum, sum_square, card_group] at h
  norm_num at h
  exact_mod_cast h.symm

theorem tensor_square_multiplicity_two :
    Module.finrank ℂ (tetra ⟶ (tetra ⊗ tetra)) = 2 := by
  have h := FDRep.scalar_product_char_eq_finrank_equivariant tetra (tetra ⊗ tetra)
  simp only [FDRep.char_tensor, Pi.mul_apply, character, ← Int.cast_mul,
    ← Int.cast_sum, sum_cube, card_group] at h
  norm_num at h
  exact_mod_cast h.symm

#print axioms tetra_simple
#print axioms tensor_square_multiplicity_two
end MO328391Character

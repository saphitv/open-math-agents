import Mathlib

namespace MO328391.Centralizers

abbrev G := alternatingGroup (Fin 4)

def fixedCount (g : G) : ℕ :=
  (Finset.univ.filter fun i : Fin 4 => g.val i = i).card

def commuting (g : G) : Finset G :=
  Finset.univ.filter fun h => h * g = g * h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem centralizer_data : ∀ g : G, g ≠ 1 →
    ((commuting g).card = 3 ∧
      ∀ h ∈ commuting g, h ≠ 1 → fixedCount h = 1) ∨
    ((commuting g).card = 4 ∧
      ∀ h ∈ commuting g, h ≠ 1 → fixedCount h = 0) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem centralizer_abelian : ∀ g : G, g ≠ 1 →
    ∀ x ∈ commuting g, ∀ y ∈ commuting g, x * y = y * x := by
  decide +kernel


def fixedChar (g : G) : ℤ := fixedCount g - 1

abbrev H (g : G) := Subgroup.centralizer ({g} : Set G)

instance decCentral (g h : G) : Decidable (h ∈ H g) :=
  decidable_of_iff (h * g = g * h) Subgroup.mem_centralizer_singleton_iff.symm

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem centralizer_square_bound : ∀ g : G,
    (∑ h : H g, (fixedChar h.val)^2) ≤ 3 * (Fintype.card (H g) : ℤ) := by
  decide +kernel

#print axioms centralizer_square_bound

end MO328391.Centralizers

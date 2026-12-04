import Mathlib

namespace OMA.S_mo_302929

inductive Face
  | bot
  | vertex (i : Fin 4)
  | edge (i : Fin 4)
  | top
  deriving DecidableEq, Fintype

def Face.below : Face → Face → Prop
  | .bot, _ => True
  | _, .top => True
  | .vertex i, .vertex j => i = j
  | .edge i, .edge j => i = j
  | .vertex i, .edge j => i = j ∨ i = j + 1
  | _, _ => False

instance (x y : Face) : Decidable (Face.below x y) := by
  cases x <;> cases y <;> dsimp [Face.below] <;> infer_instance

private theorem vertex_shatter_all :
    ∀ s : Finset (Fin 4), (∀ t : Finset (Fin 4), t ⊆ s →
      ∃ x : Face, ∀ i ∈ s, Face.below (.vertex i) x ↔ i ∈ t) → s.card ≤ 2 := by
  decide

theorem vertex_shatter_bound (s : Finset (Fin 4))
    (h : ∀ t : Finset (Fin 4), t ⊆ s →
      ∃ x : Face, ∀ i ∈ s, Face.below (.vertex i) x ↔ i ∈ t) : s.card ≤ 2 :=
  vertex_shatter_all s h

theorem adjacent_pair_shattered :
    ∀ t : Finset (Fin 4), t ⊆ {0,1} →
      ∃ x : Face, ∀ i ∈ ({0,1} : Finset (Fin 4)), Face.below (.vertex i) x ↔ i ∈ t := by
  decide

#print axioms vertex_shatter_bound
#print axioms adjacent_pair_shattered
end OMA.S_mo_302929

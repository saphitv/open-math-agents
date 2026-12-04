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

noncomputable section

/-- A set of join-irreducibles is shattered if all of its subsets are
the trace of the principal ideal below some lattice element. -/
def Shattered {L : Type*} [Lattice L] (s : Finset L) : Prop :=
  (∀ j ∈ s, SupIrred j) ∧
  ∀ t : Finset L, t ⊆ s → ∃ x : L, ∀ j ∈ s, j ≤ x ↔ j ∈ t

def VCAtMost (L : Type*) [Lattice L] (k : ℕ) : Prop :=
  ∀ s : Finset L, Shattered s → s.card ≤ k

def JoinCount (L : Type*) [Lattice L] : ℕ := Nat.card {j : L // SupIrred j}
def MeetCount (L : Type*) [Lattice L] : ℕ := Nat.card {j : L // InfIrred j}

end

private def Face.join (x y : Face) : Face :=
  if x.below y then y else if y.below x then x else
    match x, y with
    | .vertex i, .vertex j =>
      if j = i + 1 then .edge i else if i = j + 1 then .edge j else .top
    | _, _ => .top

private def Face.meet (x y : Face) : Face :=
  if x.below y then x else if y.below x then y else
    match x, y with
    | .edge i, .edge j =>
      if j = i + 1 then .vertex j else if i = j + 1 then .vertex i else .bot
    | _, _ => .bot

instance : Lattice Face where
  le := Face.below
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide
  sup := Face.join
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf := Face.meet
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

instance (x y : Face) : Decidable (x ≤ y) := inferInstanceAs (Decidable (Face.below x y))

private instance (x : Face) : Decidable (SupIrred x) := by
  unfold SupIrred IsMin
  infer_instance

private instance (x : Face) : Decidable (InfIrred x) := by
  unfold InfIrred IsMax
  infer_instance

theorem face_supIrred_iff : ∀ x : Face, SupIrred x ↔ ∃ i : Fin 4, x = Face.vertex i := by decide
theorem face_infIrred_iff : ∀ x : Face, InfIrred x ↔ ∃ i : Fin 4, x = Face.edge i := by decide

theorem face_joinCount : JoinCount Face = 4 := by
  unfold JoinCount
  rw [Nat.card_eq_fintype_card]
  decide

theorem face_meetCount : MeetCount Face = 4 := by
  unfold MeetCount
  rw [Nat.card_eq_fintype_card]
  decide


theorem face_card : Nat.card Face = 10 := by
  rw [Nat.card_eq_fintype_card]
  decide

end OMA.S_mo_302929
#print axioms OMA.S_mo_302929.face_joinCount
#print axioms OMA.S_mo_302929.face_supIrred_iff

#print axioms OMA.S_mo_302929.face_meetCount
#print axioms OMA.S_mo_302929.face_infIrred_iff
#print axioms OMA.S_mo_302929.face_card

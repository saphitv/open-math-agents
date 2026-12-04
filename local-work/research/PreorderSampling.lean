import Mathlib

namespace PreorderSampling

variable {α : Type*} (s : Setoid α)

/-- Preorders with prescribed mutual-comparability classes. -/
def Fiber :=
  {r : Preorder α // ∀ a b, s.r a b ↔ r.le a b ∧ r.le b a}

private noncomputable def quotientLE (r : Fiber s) (a b : Quotient s) : Prop :=
  r.val.le a.out b.out

private theorem quotientLE_mk (r : Fiber s) (a b : α) :
    quotientLE s r (Quotient.mk s a) (Quotient.mk s b) ↔ r.val.le a b := by
  have ha := (r.property _ _).mp (Quotient.exact (Quotient.out_eq (Quotient.mk s a)))
  have hb := (r.property _ _).mp (Quotient.exact (Quotient.out_eq (Quotient.mk s b)))
  exact ⟨fun h => r.val.le_trans _ _ _ ha.2 (r.val.le_trans _ _ _ h hb.1),
    fun h => r.val.le_trans _ _ _ ha.1 (r.val.le_trans _ _ _ h hb.2)⟩

@[instance_reducible]
noncomputable def descend (r : Fiber s) : PartialOrder (Quotient s) where
  le := quotientLE s r
  le_refl a := r.val.le_refl a.out
  le_trans _ _ _ := r.val.le_trans _ _ _
  le_antisymm a b hab hba := by
    have hs : s.r a.out b.out := (r.property _ _).mpr ⟨hab, hba⟩
    exact (Quotient.out_eq a).symm.trans ((Quotient.sound hs).trans (Quotient.out_eq b))

def lift (p : PartialOrder (Quotient s)) : Fiber s :=
  ⟨{ le := fun a b => p.le (Quotient.mk s a) (Quotient.mk s b)
     le_refl := fun _ => p.le_refl _
     le_trans := fun _ _ _ => p.le_trans _ _ _ }, fun a b => by
    change s.r a b ↔ p.le (Quotient.mk s a) (Quotient.mk s b) ∧
      p.le (Quotient.mk s b) (Quotient.mk s a)
    constructor
    · intro h
      have heq : Quotient.mk s a = Quotient.mk s b := Quotient.sound h
      rw [heq]
      exact ⟨p.le_refl _, p.le_refl _⟩
    · rintro ⟨hab, hba⟩
      exact Quotient.exact (p.le_antisymm _ _ hab hba)⟩

/-- The partial orders on the blocks are exactly the preorders in this fiber. -/
noncomputable def equivPartialOrders : Fiber s ≃ PartialOrder (Quotient s) where
  toFun := descend s
  invFun := lift s
  left_inv r := by
    apply Subtype.ext
    apply Preorder.ext
    exact quotientLE_mk s r
  right_inv p := by
    apply PartialOrder.ext
    intro a b
    change p.le (Quotient.mk s a.out) (Quotient.mk s b.out) ↔ p.le a b
    rw [Quotient.out_eq, Quotient.out_eq]

theorem card_fiber_eq : Nat.card (Fiber s) = Nat.card (PartialOrder (Quotient s)) :=
  Nat.card_congr (equivPartialOrders s)

/-- The partition associated with mutual comparability. -/
def classes (r : Preorder α) : Setoid α where
  r a b := r.le a b ∧ r.le b a
  iseqv := ⟨fun a => ⟨r.le_refl a, r.le_refl a⟩,
    fun h => ⟨h.2, h.1⟩,
    fun h₁ h₂ => ⟨r.le_trans _ _ _ h₁.1 h₂.1, r.le_trans _ _ _ h₂.2 h₁.2⟩⟩

/-- A preorder is equivalent to a partition and a partial order on its blocks. -/
noncomputable def decompose : Preorder α ≃ Σ s : Setoid α, PartialOrder (Quotient s) :=
  (Equiv.sigmaFiberEquiv classes).symm.trans <|
    Equiv.sigmaCongrRight fun s =>
      ((Equiv.refl _).subtypeEquiv (fun r => by
        change classes r = s ↔ ∀ a b, s.r a b ↔ r.le a b ∧ r.le b a
        constructor
        · rintro rfl
          exact fun _ _ => Iff.rfl
        · intro h
          ext a b
          exact (h a b).symm)).trans (equivPartialOrders s)

theorem card_total [Fintype (Setoid α)]
    [∀ s : Setoid α, Fintype (PartialOrder (Quotient s))] :
    Nat.card (Preorder α) = ∑ s : Setoid α, Fintype.card (PartialOrder (Quotient s)) := by
  rw [Nat.card_congr decompose, Nat.card_eq_fintype_card, Fintype.card_sigma]

#print axioms card_total
#print axioms decompose
#print axioms equivPartialOrders
#print axioms card_fiber_eq

end PreorderSampling

import Mathlib

namespace RationalWordFibers

variable {n : ℕ} {G : Type*} [Group G]

/-- The fiber of the word map above the given element. -/
def Fiber (w : FreeGroup (Fin n)) (g : G) :=
  { xs : Fin n → G // FreeGroup.lift xs w = g }

private theorem lift_comp (f : G →* G) (xs : Fin n → G) (w : FreeGroup (Fin n)) :
    FreeGroup.lift (f ∘ xs) w = f (FreeGroup.lift xs w) := by
  symm
  exact FreeGroup.lift_unique (f.comp (FreeGroup.lift xs)) (by intro i; simp)

/-- Automorphisms transport a word fiber bijectively to the corresponding fiber. -/
theorem card_fiber_mulEquiv (w : FreeGroup (Fin n)) (g : G) (e : G ≃* G) :
    Nat.card (Fiber w g) = Nat.card (Fiber w (e g)) := by
  refine Nat.card_congr ((Equiv.piCongrRight fun _ : Fin n => e.toEquiv).subtypeEquiv ?_)
  intro xs
  change (FreeGroup.lift xs w = g) ↔ (FreeGroup.lift (e.toMonoidHom ∘ xs) w = e g)
  rw [lift_comp e.toMonoidHom xs w]
  exact e.injective.eq_iff.symm

/-- Consequently every word satisfies the rationality criterion on finite abelian groups. -/
theorem card_fiber_pow {A : Type*} [CommGroup A] [Finite A]
    (w : FreeGroup (Fin n)) (g : A) (m : ℕ) (hm : (Nat.card A).Coprime m) :
    Nat.card (Fiber w g) = Nat.card (Fiber w (g ^ m)) := by
  let e : A ≃* A := { powCoprime hm with map_mul' := fun x y => mul_pow x y m }
  exact card_fiber_mulEquiv w g e

#print axioms card_fiber_mulEquiv
#print axioms card_fiber_pow

end RationalWordFibers

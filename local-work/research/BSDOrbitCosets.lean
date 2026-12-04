import Mathlib

namespace BSDOrbit

/-- A crossed homomorphism vanishing on a subgroup takes at most one value
per left coset, so an index bound gives a finite image. -/
theorem finite_range_le_index {G M : Type*} [Group G] [AddMonoid M]
    (ρ : G → M →+ M) (z : G → M) (hz : ∀ g h, z (g*h) = z g + ρ g (z h))
    (H : Subgroup G) [H.FiniteIndex] (hH : ∀ h ∈ H, z h = 0) :
    (Set.range z).Finite ∧ Nat.card (Set.range z) ≤ H.index := by
  let f : G ⧸ H → Set.range z := Quotient.lift (Set.rangeFactorization z) (by
    intro x y hxy
    apply Subtype.ext
    have h := hz x (x⁻¹*y)
    simpa [hH _ (QuotientGroup.leftRel_apply.mp hxy)] using h.symm)
  have hsur : Function.Surjective f := by
    rintro ⟨y, g, rfl⟩
    exact ⟨(g : G ⧸ H), rfl⟩
  exact ⟨Finite.of_surjective f hsur, Nat.card_le_card_of_surjective f hsur⟩


/-- The zero fibre is a subgroup containing H. Its left cosets are exactly
the fibres of z, so the range size actually divides the splitting index. -/
theorem range_card_dvd_index {G M : Type*} [Group G] [AddMonoid M]
    (ρ : G → M →+ M) (z : G → M) (hz : ∀ g h, z (g*h) = z g + ρ g (z h))
    (H : Subgroup G) (hH : ∀ h ∈ H, z h = 0) : Nat.card (Set.range z) ∣ H.index := by
  have hone := hH 1 H.one_mem
  let K : Subgroup G := {
    carrier := {g | z g = 0}
    one_mem' := hone
    mul_mem' := by
      intro x y (hx : z x = 0) (hy : z y = 0)
      simp [hz, hx, hy]
    inv_mem' := by
      intro x (hx : z x = 0)
      simpa [hx, hone] using (hz x⁻¹ x).symm }
  have heq (x y : G) : x⁻¹*y ∈ K ↔ z x = z y := by
    change z (x⁻¹*y) = 0 ↔ z x = z y
    constructor
    · intro h
      simpa [h] using (hz x (x⁻¹*y)).symm
    · intro h
      rw [hz, ← h, ← hz, inv_mul_cancel, hone]
  let f : G ⧸ K → Set.range z := Quotient.lift (Set.rangeFactorization z)
    (fun x y h => Subtype.ext ((heq x y).mp (QuotientGroup.leftRel_apply.mp h)))
  have hinj : Function.Injective f := by
    intro u v
    induction u using Quotient.inductionOn with | _ x =>
      induction v using Quotient.inductionOn with | _ y =>
        intro h
        apply Quotient.sound
        exact QuotientGroup.leftRel_apply.mpr ((heq x y).mpr (congrArg Subtype.val h))
  have hsur : Function.Surjective f := by
    rintro ⟨y, g, rfl⟩
    exact ⟨(g : G ⧸ K), rfl⟩
  have hcard : K.index = Nat.card (Set.range z) :=
    Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsur⟩)
  rw [← hcard]
  exact Subgroup.index_dvd_of_le (fun x hx => hH x hx)

end BSDOrbit

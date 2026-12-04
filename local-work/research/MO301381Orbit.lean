import Mathlib

namespace OMA.S_mo_301381

variable {A G L : Type*} [Fintype G] [LinearOrder L]

/-- Retain precisely the elements with minimum key among their relabelings. -/
def orbitReps (key : A → L) (act : G → A → A) (X : Finset A) : Finset A :=
  X.filter fun x => ∀ g, key x ≤ key (act g x)

theorem mem_orbitReps {key : A → L} {act : G → A → A} {X : Finset A} {y : A} :
    y ∈ orbitReps key act X ↔ y ∈ X ∧ ∀ g, key y ≤ key (act g y) :=
  Finset.mem_filter

/-- For an injective key, every orbit in an invariant set has one representative. -/
theorem orbitReps_unique [Group G] {key : A → L} {act : G → A → A} {X : Finset A}
    (hkey : Function.Injective key) (hone : ∀ x, act 1 x = x)
    (hmul : ∀ g h x, act (g * h) x = act g (act h x))
    (hstable : ∀ g x, x ∈ X → act g x ∈ X) (x : A) (hx : x ∈ X) :
    ∃! y, y ∈ orbitReps key act X ∧ ∃ g, act g x = y := by
  classical
  let keys := Finset.univ.image (fun g : G => key (act g x))
  have hk : keys.Nonempty := ⟨key x, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, congrArg key (hone x)⟩⟩
  obtain ⟨g, _, hg⟩ := Finset.mem_image.mp (keys.min'_mem hk)
  have hmin (h : G) : key (act g x) ≤ key (act h x) := by
    rw [hg]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨h, Finset.mem_univ _, rfl⟩)
  refine ⟨act g x, ⟨mem_orbitReps.mpr ⟨hstable g x hx, ?_⟩, g, rfl⟩, ?_⟩
  · intro h
    rw [← hmul]
    exact hmin _
  · rintro _ ⟨hz, h, rfl⟩
    apply hkey
    apply le_antisymm _ (hmin h)
    have hle := (mem_orbitReps.mp hz).2 (g * h⁻¹)
    simpa only [← hmul, inv_mul_cancel_right] using hle

end OMA.S_mo_301381

#print axioms OMA.S_mo_301381.orbitReps_unique

import Mathlib

namespace OMA.BicycleTorsion

open QuotientAddGroup

variable {A : Type*} [AddCommGroup A]
variable (L : A →+ A)

abbrev Critical := A ⧸ L.range

/-- The class of a half-firing is killed by two. -/
lemma half_firing_two_torsion {s a : A} (ha : L s = 2 • a) :
    2 • (a : Critical L) = 0 := by
  change 2 • (mk' L.range a) = 0
  rw [← map_nsmul]
  exact (eq_zero_iff _).mpr ⟨s, ha⟩

/-- The half-firing lift identifies two inputs exactly when they agree mod 2. -/
lemma half_firing_eq_iff (hL : Function.Injective L)
    (h2 : Function.Injective (fun a : A => 2 • a))
    {s t a b : A} (hs : L s = 2 • a) (ht : L t = 2 • b) :
    (a : Critical L) = (b : Critical L) ↔ ∃ z : A, s - t = 2 • z := by
  rw [eq_iff_sub_mem]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, hL ?_⟩
    rw [map_sub, map_nsmul, hs, ht, hz, nsmul_sub]
  · rintro ⟨z, hz⟩
    refine ⟨z, h2 ?_⟩
    change 2 • L z = 2 • (a - b)
    rw [nsmul_sub, ← hs, ← ht, ← map_sub, hz, map_nsmul]

/-- Every class killed by two is the class of a half-firing. -/
lemma half_firing_surj (c : Critical L) (hc : 2 • c = 0) :
    ∃ s a : A, L s = 2 • a ∧ (a : Critical L) = c := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective c
  change 2 • (mk' L.range a) = 0 at hc
  rw [← map_nsmul] at hc
  obtain ⟨s, hs⟩ := (eq_zero_iff _).mp hc
  exact ⟨s, a, hs, rfl⟩

/-- Addition respects the lift, including when the input vector is replaced
by any other lift of its mod-2 class. -/
lemma half_firing_add {s t a b : A} (hs : L s = 2 • a) (ht : L t = 2 • b) :
    L (s+t) = 2 • (a+b) ∧
    ((a+b : A) : Critical L) = (a : Critical L) + (b : Critical L) := by
  exact ⟨by rw [map_add, hs, ht, nsmul_add], map_add (mk' L.range) a b⟩

end OMA.BicycleTorsion
#print axioms OMA.BicycleTorsion.half_firing_eq_iff
#print axioms OMA.BicycleTorsion.half_firing_surj

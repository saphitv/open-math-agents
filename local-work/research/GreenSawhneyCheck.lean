import Mathlib

namespace GreenSawhneyCheck

set_option maxRecDepth 10000 in
theorem initial_segment {p : ℕ} (hp : p ≤ 150) :
    (p.Prime ∧ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p = q^2 + 4*r^2) ↔
    p ∈ ([41, 61, 109, 137, 149] : List ℕ) := by
  constructor
  · rintro ⟨hpp, q, r, hq, hr, heq⟩
    have qlt : q < 13 := by nlinarith
    have rlt : r < 7 := by nlinarith
    have finiteCheck : ∀ i : Fin 13, ∀ j : Fin 7, i.val.Prime → j.val.Prime →
        (i.val^2 + 4*j.val^2).Prime → i.val^2 + 4*j.val^2 ≤ 150 →
        i.val^2 + 4*j.val^2 ∈ ([41, 61, 109, 137, 149] : List ℕ) := by decide
    subst p
    exact finiteCheck ⟨q, qlt⟩ ⟨r, rlt⟩ hq hr hpp hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨by decide, 5, 2, by decide, by decide, rfl⟩
    · exact ⟨by decide, 5, 3, by decide, by decide, rfl⟩
    · exact ⟨by decide, 3, 5, by decide, by decide, rfl⟩
    · exact ⟨by decide, 11, 2, by decide, by decide, rfl⟩
    · exact ⟨by decide, 7, 5, by decide, by decide, rfl⟩

end GreenSawhneyCheck
#print axioms GreenSawhneyCheck.initial_segment

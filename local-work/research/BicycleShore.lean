import Mathlib

namespace OMA.BicycleTorsion

/-- Two shores of the same cut in a connected graph are equal once their
membership values agree at the root. -/
lemma rooted_shore_unique {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (root : V) (s t : V → Bool) (hroot : s root = t root)
    (h : ∀ u v, G.Adj u v → (s u != s v) = (t u != t v)) :
    s = t := by
  have across {u v : V} (adj : G.Adj u v) (hu : s u = t u) : s v = t v := by
    have he := h u v adj
    rw [hu] at he
    cases ht : t u <;> cases hv : s v <;> cases hv' : t v <;> simp_all
  funext v
  obtain ⟨p⟩ := hG root v
  have along {x y : V} (q : G.Walk x y) : s x = t x → s y = t y := by
    induction q with
    | nil => exact id
    | cons adj _ ih => exact fun he => ih (across adj he)
  exact along p hroot

end OMA.BicycleTorsion
#print axioms OMA.BicycleTorsion.rooted_shore_unique

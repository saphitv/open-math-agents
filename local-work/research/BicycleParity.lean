import Mathlib

namespace OMA.BicycleTorsion

variable {V E : Type*} [DecidableEq V] [Fintype E]
variable (tail head : E → V)
variable (shore : V → Bool)

def indicator (v : V) : ℤ := if shore v then 1 else 0

/-- Firing the indicator of a shore contributes a signed unit across every
crossing edge, and zero across every other edge. -/
def firing (v : V) : ℤ :=
  ∑ e : E, (indicator shore (tail e) - indicator shore (head e)) *
    ((if tail e = v then 1 else 0) - (if head e = v then 1 else 0))

def incidentCut (v : V) : Finset E :=
  Finset.univ.filter fun e => (tail e = v ∨ head e = v) ∧ shore (tail e) ≠ shore (head e)

/-- Signs disappear modulo 2, leaving the parity of the incident cut edges. -/
lemma firing_cast (v : V) :
    (firing tail head shore v : ZMod 2) = ((incidentCut tail head shore v).card : ZMod 2) := by
  classical
  rw [firing, Int.cast_sum, Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one, incidentCut, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : tail e = v <;> by_cases hh : head e = v
  · simp [ht, hh]
  · cases h₁ : shore (tail e) <;> cases h₂ : shore (head e) <;>
      rw [ht] at h₁ <;> norm_num [indicator, ht, hh, h₁, h₂] <;> decide
  · cases h₁ : shore (tail e) <;> cases h₂ : shore (head e) <;>
      rw [hh] at h₂ <;> norm_num [indicator, ht, hh, h₁, h₂] <;> decide
  · simp [ht, hh]

/-- A bicycle cut has an even firing vector, so it can be halved over ℤ. -/
lemma bicycle_firing_even (h : ∀ v, Even (incidentCut tail head shore v).card) :
    ∃ a : V → ℤ, ∀ v, firing tail head shore v = 2 • a v := by
  have hd (v : V) : (2 : ℤ) ∣ firing tail head shore v := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    rw [firing_cast]
    exact (ZMod.natCast_eq_zero_iff_even).mpr (h v)
  choose a ha using hd
  exact ⟨a, fun v => by simpa [nsmul_eq_mul] using ha v⟩

end OMA.BicycleTorsion
#print axioms OMA.BicycleTorsion.bicycle_firing_even

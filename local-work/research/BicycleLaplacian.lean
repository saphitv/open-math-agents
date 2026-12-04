import Mathlib

namespace OMA.BicycleTorsion

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
variable (tail head : E → V)

def fireVec (a : V → ℤ) (v : V) : ℤ :=
  ∑ e : E, (a (tail e) - a (head e)) *
    ((if tail e = v then 1 else 0) - (if head e = v then 1 else 0))

lemma firing_energy (a : V → ℤ) :
    (∑ v : V, a v * fireVec tail head a v) =
      ∑ e : E, (a (tail e) - a (head e)) ^ 2 := by
  classical
  simp only [fireVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp_rw [← mul_assoc, mul_comm (a _) (a (tail e) - a (head e)), mul_assoc,
    ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  simp [pow_two]

/-- Extend a vector off the root by zero. -/
def rootedLift (root : V) (a : {v : V // v ≠ root} → ℤ) (v : V) : ℤ :=
  if h : v ≠ root then a ⟨v, h⟩ else 0

/-- Reduced integer Laplacian for an oriented edge list. Parallel edges
are counted separately and the orientation does not affect the map. -/
def rootedFiring (root : V) : ({v : V // v ≠ root} → ℤ) →+ ({v : V // v ≠ root} → ℤ) where
  toFun a v := fireVec tail head (rootedLift root a) v
  map_zero' := by ext v; simp [fireVec, rootedLift]
  map_add' a b := by
    ext v
    have h (w : V) : rootedLift root (a+b) w = rootedLift root a w + rootedLift root b w := by
      by_cases hw : w ≠ root <;> simp [rootedLift, hw]
    simp_rw [Pi.add_apply, fireVec, h]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    ring

lemma rootedFiring_injective {G : SimpleGraph V} (hG : G.Connected)
    (cover : ∀ ⦃v w⦄, G.Adj v w →
      ∃ e, (tail e = v ∧ head e = w) ∨ (tail e = w ∧ head e = v))
    (root : V) : Function.Injective (rootedFiring tail head root) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).mp
  apply eq_bot_iff.mpr
  intro a ha
  change rootedFiring tail head root a = 0 at ha
  let u := rootedLift root a
  have hsum : ∑ e : E, (u (tail e) - u (head e)) ^ 2 = 0 := by
    rw [← firing_energy]
    apply Finset.sum_eq_zero
    intro v _
    by_cases hv : v = root
    · simp [u, rootedLift, hv]
    · have hz := congrFun ha ⟨v, hv⟩
      change fireVec tail head u v = 0 at hz
      simp [hz]
  have edges (e : E) : u (tail e) = u (head e) := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => sq_nonneg
      (u (tail e) - u (head e)))).mp hsum e (Finset.mem_univ e)
    have h' := mul_self_eq_zero.mp (by simpa only [pow_two] using h)
    omega
  have across {v w : V} (h : G.Adj v w) : u v = u w := by
    obtain ⟨e, h⟩ := cover h
    rcases h with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · simpa [hv, hw] using edges e
    · simpa [hv, hw] using (edges e).symm
  have along {v w : V} (p : G.Walk v w) : u v = u w := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (across h).trans ih
  change a = 0
  ext v
  obtain ⟨p⟩ := hG v.val root
  simpa [u, rootedLift, v.property] using along p

end OMA.BicycleTorsion
#print axioms OMA.BicycleTorsion.rootedFiring_injective

import Mathlib

namespace OMA.S_mo_316528

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

open MeasureTheory

theorem cell_volume {n : ℕ} (L : Submodule ℤ (Space n)) [DiscreteTopology L] [IsZLattice ℝ L]
    (q : Space n → Space n) (hq : Measurable q) (hmem : ∀ x, q x ∈ L)
    (htrans : ∀ (z : L) (x : Space n), q ((z : Space n) + x) = (z : Space n) + q x) :
    volume {x | q x = 0} = MeasureTheory.addCovolume L (Space n) volume := by
  have hf : IsAddFundamentalDomain L {x | q x = 0} volume := by
    apply IsAddFundamentalDomain.mk' (hq (measurableSet_singleton 0) |>.nullMeasurableSet)
    intro x
    let a : L := ⟨-q x, L.neg_mem (hmem x)⟩
    refine ⟨a, ?_, ?_⟩
    · change q ((a : Space n) + x) = 0
      rw [htrans]
      exact neg_add_cancel _
    · intro z hz
      change q ((z : Space n) + x) = 0 at hz
      rw [htrans] at hz
      exact Subtype.ext (eq_neg_of_add_eq_zero_left hz)
  have : MeasurableVAdd L (Space n) := (inferInstance : MeasurableVAdd L.toAddSubgroup (Space n))
  have : VAddInvariantMeasure L (Space n) volume :=
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup (Space n) volume)
  exact (hf.covolume_eq_volume volume).symm

end OMA.S_mo_316528
#print axioms OMA.S_mo_316528.cell_volume

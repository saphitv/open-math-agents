import Mathlib

namespace OMA.S_mo_301425

open Set
open scoped ENNReal NNReal

private theorem variation_compare_on {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (p : ℝ → E) (q : ℝ → F) (C : ℝ≥0) (s : Set ℝ)
    (h : ∀ x ∈ s, ∀ y ∈ s, edist (p x) (p y) ≤ (C : ℝ≥0∞) * edist (q x) (q y)) :
    eVariationOn p s ≤ (C : ℝ≥0∞) * eVariationOn q s := by
  apply iSup_le
  rintro ⟨n, ⟨u, hu, hus⟩⟩
  calc
    (∑ i ∈ Finset.range n, edist (p (u (i + 1))) (p (u i))) ≤
        ∑ i ∈ Finset.range n, (C : ℝ≥0∞) * edist (q (u (i + 1))) (q (u i)) :=
      Finset.sum_le_sum (fun i _ => h _ (hus _) _ (hus _))
    _ = (C : ℝ≥0∞) * ∑ i ∈ Finset.range n, edist (q (u (i + 1))) (q (u i)) := by
      rw [Finset.mul_sum]
    _ ≤ (C : ℝ≥0∞) * eVariationOn q s := by grw [eVariationOn.sum_le hu hus]

/-- Add the locally valid chord comparisons along a subordinate partition of the interval. -/
theorem local_variation_le {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    (p : ℝ → E) (q : ℝ → F) (C : ℝ≥0)
    (hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧
      ∀ x ∈ Icc (0 : ℝ) 1 ∩ U, ∀ y ∈ Icc (0 : ℝ) 1 ∩ U,
        edist (p x) (p y) ≤ (C : ℝ≥0∞) * edist (q x) (q y)) :
    eVariationOn p (Icc (0 : ℝ) 1) ≤ (C : ℝ≥0∞) * eVariationOn q (Icc (0 : ℝ) 1) := by
  let J := Icc (0 : ℝ) 1
  choose U hU hmem hcmp using fun t : J => hloc t t.property
  let cover (t : J) : Set J := Subtype.val ⁻¹' U t
  obtain ⟨T,hzero,hmono,⟨m,hm⟩,hsub⟩ := exists_monotone_Icc_subset_open_cover_Icc
    (a := (0:ℝ)) (b := 1) zero_le_one (c := cover)
    (fun i => (hU i).preimage continuous_subtype_val)
    (fun t _ => mem_iUnion.mpr ⟨t,hmem t⟩)
  let r (i : ℕ) : ℝ := T i
  have hr : Monotone r := fun _ _ h => hmono h
  have hp := eVariationOn.sum' p (n := m) hr
  have hq := eVariationOn.sum' q (n := m) hr
  rw [show r 0 = 0 from hzero, show r m = 1 from hm _ le_rfl] at hp hq
  rw [← hp, ← hq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨j,hj⟩ := hsub i
  have hpiece : Icc (r i) (r (i+1)) ⊆ J ∩ U j := by
    intro x hx
    have hxJ : x ∈ J := ⟨(T i).property.1.trans hx.1, hx.2.trans (T (i+1)).property.2⟩
    exact ⟨hxJ, hj (show (⟨x,hxJ⟩ : J) ∈ Icc (T i) (T (i+1)) from hx)⟩
  exact variation_compare_on p q C _ (fun x hx y hy => hcmp j x (hpiece hx) y (hpiece hy))

end OMA.S_mo_301425

#print axioms OMA.S_mo_301425.local_variation_le

import OMAStatements.S_mo_310646

namespace OMA.S_mo_310646
open MeasureTheory Set

theorem angleFrom_measurable (o : ℂ) (β : ℝ) : Measurable (angleFrom o β) := by
  let s := fun z : ℂ => Complex.arg ((z - o) * Complex.exp (-((β : ℂ) * Complex.I)))
  have hs : Measurable s := Complex.measurable_arg.comp
    ((measurable_id.sub measurable_const).mul measurable_const)
  exact Measurable.ite (measurableSet_le measurable_const hs) hs (hs.add measurable_const)

theorem angleFrom_mem (o : ℂ) (β : ℝ) (z : ℂ) :
    angleFrom o β z ∈ Ico 0 (Real.pi + Real.pi) := by
  let w := (z - o) * Complex.exp (-((β : ℂ) * Complex.I))
  change 0 ≤ (if 0 ≤ w.arg then w.arg else w.arg + 2 * Real.pi) ∧
    (if 0 ≤ w.arg then w.arg else w.arg + 2 * Real.pi) < Real.pi + Real.pi
  split_ifs with h
  · exact ⟨h, by linarith [Complex.arg_le_pi w, Real.pi_pos]⟩
  · constructor <;> linarith [Complex.neg_pi_lt_arg w, Real.pi_pos]

theorem area_properties (K : Set ℂ) (hK : IsCompact K) (o : ℂ) (ho : o ∈ interior K) (β : ℝ) :
    0 < volume.real K ∧ Monotone (swept K o β) ∧ swept K o β 0 = 0 ∧
    swept K o β (Real.pi + Real.pi) = volume.real K ∧
    ∀ a b : ℝ, a ≤ b → sectorArea K o β a b = swept K o β b - swept K o β a := by
  let S := fun t : ℝ => K ∩ (angleFrom o β ⁻¹' Iio t)
  have hmono : Monotone S := fun _ _ hab _ hx => ⟨hx.1, hx.2.trans_le hab⟩
  have hfin (t : ℝ) : volume (S t) ≠ ⊤ :=
    measure_ne_top_of_subset inter_subset_left hK.measure_ne_top
  refine ⟨ENNReal.toReal_pos (volume.measure_pos_of_nonempty_interior ⟨o, ho⟩).ne' hK.measure_ne_top,
    fun a b hab => measureReal_mono (hmono hab) (hfin b), ?_, ?_, ?_⟩
  · have h : S 0 = ∅ := eq_empty_iff_forall_notMem.2 fun z hz =>
      (angleFrom_mem o β z).1.not_gt hz.2
    change volume.real (S 0) = 0
    rw [h, measureReal_empty]
  · have h : S (Real.pi + Real.pi) = K :=
      Subset.antisymm inter_subset_left (fun z hz => ⟨hz, (angleFrom_mem o β z).2⟩)
    change volume.real (S (Real.pi + Real.pi)) = volume.real K
    rw [h]
  · intro a b hab
    have h : K ∩ (angleFrom o β ⁻¹' Ico a b) = S b \ S a := by
      ext z
      simp only [S, mem_inter_iff, mem_preimage, mem_Ico, mem_Iio, mem_sdiff]
      grind
    unfold sectorArea
    rw [h]
    exact measureReal_sdiff (hmono hab)
      (hK.measurableSet.inter (angleFrom_measurable o β measurableSet_Iio)) (hfin b)

end OMA.S_mo_310646

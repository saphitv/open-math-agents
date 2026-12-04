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


open Filter Topology
/-- Every nonempty first-half-turn angular interval captures a small open patch
of the body, since the center is an interior point. -/
private theorem swept_strict (K : Set ℂ) (hK : IsCompact K) (o : ℂ) (ho : o ∈ interior K)
    (β : ℝ) : StrictMonoOn (swept K o β) (Icc 0 Real.pi) := by
  intro a ha b hb hab
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ho)
  let t := (a+b)/2
  have hat : a < t := by dsimp [t]; linarith
  have htb : t < b := by dsimp [t]; linarith
  have ht0 : 0 < t := ha.1.trans_lt hat
  have htπ : t < Real.pi := htb.trans_le hb.2
  let w : ℂ := ((r/2 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  let z := o + w * Complex.exp ((β : ℂ) * Complex.I)
  let rot (v : ℂ) := (v-o) * Complex.exp (-((β : ℂ) * Complex.I))
  have hz : rot z = w := by
    simp [rot, z, mul_assoc, ← Complex.exp_add]
  have hw : w.arg = t := by
    rw [show w = _ from rfl, Complex.arg_real_mul _ (half_pos hr), Complex.arg_exp_mul_I,
      toIocMod_eq_self]
    exact ⟨by linarith [Real.pi_pos], by linarith⟩
  have hzn : z ∈ Metric.ball o r := by
    rw [Metric.mem_ball, dist_eq_norm]
    simp [z, w, norm_mul, Complex.norm_exp_ofReal_mul_I, abs_of_pos (half_pos hr)]
    linarith
  have hrot : Continuous rot := (continuous_id.sub continuous_const).mul continuous_const
  have harg : ContinuousAt (fun v => (rot v).arg) z :=
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.mpr
      ⟨by rw [hz, hw]; exact htπ.ne, by
        intro h
        have hh : (rot z).arg = 0 := by rw [h, Complex.arg_zero]
        rw [hz, hw] at hh
        linarith⟩)).comp hrot.continuousAt
  have near : ∀ᶠ v in nhds z, (rot v).arg ∈ Ioo a b :=
    harg (Ioo_mem_nhds (by rwa [hz, hw]) (by rwa [hz, hw]))
  have hsect : K ∩ (angleFrom o β ⁻¹' Ico a b) ∈ nhds z := by
    filter_upwards [(Metric.isOpen_ball.mem_nhds hzn), near] with v hv hv'
    refine ⟨hball hv, ?_⟩
    change (if 0 ≤ (rot v).arg then (rot v).arg else (rot v).arg + 2*Real.pi) ∈ Ico a b
    rw [if_pos (ha.1.trans hv'.1.le)]
    exact ⟨hv'.1.le, hv'.2⟩
  have hpos := measure_pos_of_mem_nhds (volume : Measure ℂ) hsect
  have hfin : volume (K ∩ (angleFrom o β ⁻¹' Ico a b)) ≠ ⊤ :=
    ne_top_of_le_ne_top hK.measure_ne_top (measure_mono inter_subset_left)
  have hreal : 0 < sectorArea K o β a b := ENNReal.toReal_pos hpos.ne' hfin
  rw [(area_properties K hK o ho β).2.2.2.2 a b hab.le] at hreal
  linarith

end OMA.S_mo_310646

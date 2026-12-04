import OMAStatements.S_mo_310646

-- Credit: @saphitv
open MeasureTheory Set Filter Topology OMA.S_mo_310646

/-- Swept areas of interior rays whose full line bisects the area. -/
private def bisectingLevels (F : ℝ → ℝ) (P d : ℝ) : Set ℝ :=
  {v | ∃ t ∈ Ioo 0 P, F t = v ∧ F (P+t) - F t = 4*d}

private theorem angleFrom_measurable (o : ℂ) (β : ℝ) : Measurable (angleFrom o β) := by
  let s := fun z : ℂ => Complex.arg ((z - o) * Complex.exp (-((β : ℂ) * Complex.I)))
  have hs : Measurable s := Complex.measurable_arg.comp
    ((measurable_id.sub measurable_const).mul measurable_const)
  exact Measurable.ite (measurableSet_le measurable_const hs) hs (hs.add measurable_const)

private theorem angleFrom_mem (o : ℂ) (β : ℝ) (z : ℂ) :
    angleFrom o β z ∈ Ico 0 (Real.pi + Real.pi) := by
  let w := (z - o) * Complex.exp (-((β : ℂ) * Complex.I))
  change 0 ≤ (if 0 ≤ w.arg then w.arg else w.arg + 2 * Real.pi) ∧
    (if 0 ≤ w.arg then w.arg else w.arg + 2 * Real.pi) < Real.pi + Real.pi
  split_ifs with h
  · exact ⟨h, by linarith [Complex.arg_le_pi w, Real.pi_pos]⟩
  · constructor <;> linarith [Complex.neg_pi_lt_arg w, Real.pi_pos]

private theorem area_properties (K : Set ℂ) (hK : IsCompact K) (o : ℂ) (ho : o ∈ interior K) (β : ℝ) :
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
      simp only [S, mem_inter_iff, mem_preimage, mem_Ico, mem_Iio, Set.mem_sdiff]
      grind
    unfold sectorArea
    rw [h]
    exact measureReal_sdiff (hmono hab)
      (hK.measurableSet.inter (angleFrom_measurable o β measurableSet_Iio)) (hfin b)

private theorem eight_iff_levels (F : ℝ → ℝ) (P d : ℝ) (hF : Monotone F)
    (h0 : F 0 = 0) (ht : F (P+P) = 8*d) (hd : 0 < d) :
    Eight (fun a b => F b - F a) P d ↔
      F P = 4*d ∧ d ∈ bisectingLevels F P d ∧
      2*d ∈ bisectingLevels F P d ∧ 3*d ∈ bisectingLevels F P d := by
  constructor
  · rintro ⟨u, hu0, hu4, hu, steps⟩
    have s0 := steps 0
    have s1 := steps 1
    have s2 := steps 2
    have s3 := steps 3
    change F (u 1) - F (u 0) = d ∧ F (P + u 1) - F (P + u 0) = d at s0
    change F (u 2) - F (u 1) = d ∧ F (P + u 2) - F (P + u 1) = d at s1
    change F (u 3) - F (u 2) = d ∧ F (P + u 3) - F (P + u 2) = d at s2
    change F (u 4) - F (u 3) = d ∧ F (P + u 4) - F (P + u 3) = d at s3
    rw [hu0, h0, sub_zero, add_zero] at s0
    rw [hu4] at s3
    have hp : F P = 4*d := by linarith only [s0.1, s1.1, s2.1, s3.1]
    have interior (i : Fin 5) (hi : 0 < i) (hi' : i < 4) : u i ∈ Ioo 0 P := by
      rw [← hu0, ← hu4]
      exact ⟨hu hi, hu hi'⟩
    refine ⟨hp, ⟨u 1, interior 1 (by decide) (by decide), s0.1, ?_⟩,
      ⟨u 2, interior 2 (by decide) (by decide), ?_, ?_⟩,
      ⟨u 3, interior 3 (by decide) (by decide), ?_, ?_⟩⟩
    all_goals linarith only [hp, s0.1, s0.2, s1.1, s1.2, s2.1, s2.2]
  · rintro ⟨hp, ⟨x, hx, fx, bx⟩, ⟨y, _, fy, by'⟩, ⟨z, hz, fz, bz⟩⟩
    have hxy : x < y := hF.reflect_lt (by linarith only [fx, fy, hd])
    have hyz : y < z := hF.reflect_lt (by linarith only [fy, fz, hd])
    refine ⟨![0, x, y, z, P], rfl, rfl, Fin.strictMono_iff_lt_succ.mpr ?_, ?_⟩
    · intro i
      fin_cases i
      · exact hx.1
      · exact hxy
      · exact hyz
      · exact hz.2
    · intro i
      fin_cases i
      · change F x - F 0 = d ∧ F (P + x) - F (P + 0) = d
        rw [add_zero]
        constructor <;> linarith only [h0, fx, bx, hp]
      · change F y - F x = d ∧ F (P + y) - F (P + x) = d
        constructor <;> linarith only [fx, fy, bx, by']
      · change F z - F y = d ∧ F (P + z) - F (P + y) = d
        constructor <;> linarith only [fy, fz, by', bz]
      · change F P - F z = d ∧ F (P + P) - F (P + z) = d
        constructor <;> linarith only [hp, fz, ht, bz]

/-- Each half-turn contains between three and five equal sectors' worth of area. -/
private theorem eight_depth (F : ℝ → ℝ) (P d : ℝ) (hF : Monotone F) (h0 : F 0 = 0)
    (h : Eight (fun a b => F b - F a) P d) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ P) :
    3*d ≤ F (P+t) - F t ∧ F (P+t) - F t ≤ 5*d := by
  obtain ⟨u, hu0, hu4, _, hstep⟩ := h
  have first : ∀ i : Fin 5, F (u i) = (i.val : ℝ) * d := by
    intro i
    induction i using Fin.induction with
    | zero => simp [hu0, h0]
    | succ i ih =>
      have hi := (hstep i).1
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add_one] at ih ⊢
      dsimp only at hi
      linarith
  have hP : F P = 4*d := by simpa [hu4] using first 4
  have second : ∀ i : Fin 5, F (P + u i) = (4 + (i.val : ℝ)) * d := by
    intro i
    induction i using Fin.induction with
    | zero => simp [hu0, hP]
    | succ i ih =>
      have hi := (hstep i).2
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add_one] at ih ⊢
      dsimp only at hi
      linarith
  have bounds : ∃ i : Fin 4, u i.castSucc ≤ t ∧ t ≤ u i.succ := by
    rcases le_total t (u 1) with h1 | h1
    · exact ⟨0, hu0.le.trans ht, h1⟩
    rcases le_total t (u 2) with h2 | h2
    · exact ⟨1, h1, h2⟩
    rcases le_total t (u 3) with h3 | h3
    · exact ⟨2, h2, h3⟩
    · exact ⟨3, h3, ht'.trans hu4.ge⟩
  obtain ⟨i, hlo, hhi⟩ := bounds
  have lo := sub_le_sub (hF (add_le_add_right hlo P)) (hF hhi)
  have hi := sub_le_sub (hF (add_le_add_right hhi P)) (hF hlo)
  simp only [first, second, Fin.val_castSucc, Fin.val_succ, Nat.cast_add_one] at lo hi
  constructor <;> linarith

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
    simp [z, w, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]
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
    harg (Ioo_mem_nhds (by change a < (rot z).arg; simpa only [hz, hw] using hat)
      (by change (rot z).arg < b; simpa only [hz, hw] using htb))
  have hsect : K ∩ (angleFrom o β ⁻¹' Ico a b) ∈ nhds z := by
    filter_upwards [(Metric.isOpen_ball.mem_nhds hzn), near] with v hv hv'
    refine ⟨hball hv, ?_⟩
    change (if 0 ≤ (rot v).arg then (rot v).arg else (rot v).arg + 2*Real.pi) ∈ Ico a b
    rw [if_pos (ha.1.trans hv'.1.le)]
    exact ⟨hv'.1.le, hv'.2⟩
  have hpos := Measure.measure_pos_of_mem_nhds (volume : Measure ℂ) hsect
  have hfin : volume (K ∩ (angleFrom o β ⁻¹' Ico a b)) ≠ ⊤ :=
    ne_top_of_le_ne_top hK.measure_ne_top (measure_mono inter_subset_left)
  have hreal : 0 < sectorArea K o β a b := ENNReal.toReal_pos hpos.ne' hfin
  rw [(area_properties K hK o ho β).2.2.2.2 a b hab.le] at hreal
  linarith

private theorem eight_congr {W V : ℝ → ℝ → ℝ} {P d : ℝ}
    (h : ∀ a b, a ≤ b → W a b = V a b) : Eight W P d ↔ Eight V P d := by
  have move {W V : ℝ → ℝ → ℝ} (eq : ∀ a b, a ≤ b → W a b = V a b) :
      Eight W P d → Eight V P d := by
    rintro ⟨u, h0, h4, hu, hstep⟩
    refine ⟨u, h0, h4, hu, fun i => ?_⟩
    have hle : u i.castSucc ≤ u i.succ := (hu (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).le
    simpa only [eq _ _ hle, eq _ _ (add_le_add_right hle P)] using hstep i
  exact ⟨move h, move (fun a b hab => (h a b hab).symm)⟩

private theorem cutAtArea_eq {F : ℝ → ℝ} {v t : ℝ}
    (h : StrictMonoOn F (Icc 0 Real.pi)) (ht : t ∈ Icc 0 Real.pi) (hv : F t = v) :
    cutAtArea F v = t := by
  have he : {x : ℝ | x ∈ Icc 0 Real.pi ∧ F x = v} = {t} := by
    ext x
    constructor
    · rintro ⟨hx, heq⟩
      exact h.injOn hx ht (heq.trans hv.symm)
    · rintro (rfl : x = t)
      exact ⟨ht, hv⟩
  rw [cutAtArea, he, csInf_singleton]

theorem OMA.solution : type_of% @OMA.S_mo_310646.main := by
  intro K hK _ o ho β
  let d := volume.real K / 8
  let F := swept K o β
  let W := sectorArea K o β
  obtain ⟨hA, hF, h0, hfull, hW⟩ := area_properties K hK o ho β
  have hstrict := swept_strict K hK o ho β
  have hW' : Eight W Real.pi d ↔ Eight (fun a b => F b - F a) Real.pi d := eight_congr hW
  have hcrit := eight_iff_levels F Real.pi d hF h0
    (show F (Real.pi+Real.pi) = 8*d by dsimp [F,d]; linarith) (by dsimp [d]; positivity)
  constructor
  · constructor
    · intro h
      obtain ⟨hπ, h1, h2, h3⟩ := hcrit.mp (hW'.mp h)
      refine ⟨hπ, fun v hv => ?_⟩
      have hmem : v ∈ bisectingLevels F Real.pi d := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact h1
        · exact h2
        · exact h3
      obtain ⟨t, ht, hv', hhalf⟩ := hmem
      change cutAtArea F v ∈ Ioo 0 Real.pi ∧ F (cutAtArea F v) = v ∧
        W (cutAtArea F v) (Real.pi + cutAtArea F v) = 4*d
      rw [cutAtArea_eq hstrict ⟨ht.1.le, ht.2.le⟩ hv']
      exact ⟨ht, hv', (hW _ _ (by linarith [Real.pi_pos])).trans hhalf⟩
    · rintro ⟨hπ, hcuts⟩
      apply hW'.mpr
      apply hcrit.mpr
      have hmem (v : ℝ) (hv : v ∈ ({d, 2*d, 3*d} : Finset ℝ)) :
          v ∈ bisectingLevels F Real.pi d := by
        obtain ⟨ht, hlevel, hhalf⟩ := hcuts v hv
        exact ⟨cutAtArea F v, ht, hlevel, (hW _ _ (by linarith [Real.pi_pos])).symm.trans hhalf⟩
      exact ⟨hπ, hmem _ (by simp), hmem _ (by simp), hmem _ (by simp)⟩
  · intro h t ht
    rw [hW t (Real.pi+t) (by linarith [Real.pi_pos])]
    exact eight_depth F Real.pi d hF h0 (hW'.mp h) t ht.1 ht.2

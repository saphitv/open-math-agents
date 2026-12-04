import Mathlib

namespace MO327324Cover

open Set Metric MeasureTheory Filter
open scoped Topology ENNReal

/-- Finite disjoint open balls of any prescribed maximum radius cover a measurable
set up to any prescribed error for a finite Borel measure. -/
theorem finite_disjoint_balls {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] {s : Set E} (hs : MeasurableSet s)
    {κ : ℝ} (hκ : 0 < κ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (t : Finset E) (r : E → ℝ), (↑t : Set E) ⊆ s ∧
      (∀ x ∈ t, 0 < r x ∧ r x < κ) ∧
      (↑t : Set E).PairwiseDisjoint (fun x => ball x (r x)) ∧
      μ (s \ ⋃ x ∈ t, ball x (r x)) < ε := by
  classical
  let f (x : E) := {r : ℝ | μ (sphere x r) = 0}
  have small (x : E) (_ : x ∈ s) (δ : ℝ) (hδ : 0 < δ) :
      (f x ∩ Ioo 0 δ).Nonempty := by
    obtain ⟨r,hr,hn⟩ := exists_null_frontier_thickening μ ({x} : Set E) hδ
    rw [Metric.thickening_singleton, frontier_ball x hr.1.ne'] at hn
    exact ⟨r,hn,hr⟩
  obtain ⟨t,r,tc,ts,rr,covered,disj⟩ :=
    Besicovitch.exists_disjoint_closedBall_covering_ae μ f s small (fun _ => κ) (fun _ _ => hκ)
  have spheres : μ (⋃ x ∈ t, sphere x (r x)) = 0 :=
    (measure_biUnion_null_iff tc).mpr fun x hx => (rr x hx).1
  have hc : μ (s \ ⋃ x ∈ t, ball x (r x)) = 0 := by
    apply measure_mono_null _ (measure_union_null covered spheres)
    rintro x ⟨hxs, hxb⟩
    by_cases hh : x ∈ ⋃ y ∈ t, closedBall y (r y)
    · right
      obtain ⟨y,hy,hyx⟩ := mem_iUnion₂.mp hh
      apply mem_iUnion₂.mpr
      refine ⟨y,hy,?_⟩
      rw [← closedBall_sdiff_ball]
      exact ⟨hyx,fun he => hxb (mem_iUnion₂.mpr ⟨y,hy,he⟩)⟩
    · exact Or.inl ⟨hxs,hh⟩
  have : Countable t := tc.to_subtype
  let rest (u : Finset t) := s \ ⋃ y ∈ u, ball (y : E) (r y)
  have measurable (u : Finset t) : MeasurableSet (rest u) :=
    hs.diff (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball).measurableSet
  have anti : Antitone rest := by
    intro a b hab x hx
    exact ⟨hx.1,fun h => hx.2 (biUnion_mono (fun y hy => hab hy) (fun _ _ => Subset.rfl) h)⟩
  have inter : ⋂ u, rest u = s \ ⋃ x ∈ t, ball x (r x) := by
    ext x
    constructor
    · intro h
      refine ⟨(mem_iInter.mp h ∅).1,?_⟩
      rintro g
      obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp g
      let z : t := ⟨y,hy⟩
      exact (mem_iInter.mp h {z}).2 (mem_iUnion₂.mpr ⟨z,Finset.mem_singleton_self _,hxy⟩)
    · rintro ⟨hxs,hxb⟩
      apply mem_iInter.mpr
      intro u
      refine ⟨hxs,?_⟩
      intro h
      obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp h
      exact hxb (mem_iUnion₂.mpr ⟨y.val,y.property,hxy⟩)
  have lim := tendsto_measure_iInter_atTop (μ := μ) (fun u => (measurable u).nullMeasurableSet)
    anti ⟨∅,measure_ne_top _ _⟩
  rw [inter,hc] at lim
  obtain ⟨u,hu⟩ := (lim.eventually (gt_mem_nhds hε)).exists
  let a := u.image Subtype.val
  refine ⟨a,r,?_,?_,?_,?_⟩
  · rintro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact ts y.property
  · intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact (rr y y.property).2
  · intro x hx y hy hxy
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hy
    exact (disj v.property w.property hxy).mono ball_subset_closedBall ball_subset_closedBall
  · simpa [a,rest,Function.comp_def] using hu

open scoped InnerProductSpace

/-- The unit sphere in real dimension n+1 has finite n-dimensional Hausdorff
measure. Each closed hemisphere is the smooth image of a bounded chart region. -/
theorem sphere_hausdorffMeasure_lt_top {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1) :
    μH[(n : ℝ)] (sphere (0 : E) 1) < ⊤ := by
  classical
  have : Fact (Module.finrank ℝ E = n+1) := ⟨hdim⟩
  let hemi (v : E) := {x : E | x ∈ sphere (0 : E) 1 ∧ ⟪v,x⟫_ℝ ≤ 0}
  have half (v : E) (hv : ‖v‖ = 1) : μH[(n : ℝ)] (hemi v) < ⊤ := by
    let F := (ℝ ∙ v)ᗮ
    let param : F → E := fun w => stereoInvFunAux v (w:E)
    have dimF : Module.finrank ℝ F = n :=
      Submodule.finrank_orthogonal_span_singleton (by intro eq; simp [eq] at hv)
    have sm : ContDiff ℝ 1 param :=
      contDiff_stereoInvFunAux.comp F.subtypeL.contDiff
    let B := closedBall (0 : F) 2
    obtain ⟨C,hC⟩ := sm.contDiffOn.exists_lipschitzOnWith (s := B) one_ne_zero
      (convex_closedBall _ _) (isCompact_closedBall _ _)
    have bounded : μH[(n : ℝ)] B < ⊤ := by
      rw [← dimF]
      exact (isCompact_closedBall _ _).measure_lt_top
    have sub : hemi v ⊆ param '' B := by
      rintro x ⟨hx,hs⟩
      let z : sphere (0 : E) 1 := ⟨x,hx⟩
      have hxn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
      have ne : x ≠ v := by
        intro eq
        rw [eq,real_inner_self_eq_norm_sq,hv] at hs
        norm_num at hs
      refine ⟨stereoToFun v x,?_,?_⟩
      · change dist _ 0 ≤ 2
        rw [dist_zero_right,stereoToFun_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg]
        · have proj := F.norm_orthogonalProjectionOnto_apply_le x
          rw [hxn] at proj
          change 2 / (1 - ⟪v,x⟫_ℝ) * _ ≤ 2
          have pos : 0 < 1 - ⟪v,x⟫_ℝ := by linarith
          calc
            _ ≤ (2 / (1 - ⟪v,x⟫_ℝ)) * 1 := mul_le_mul_of_nonneg_left proj (by positivity)
            _ ≤ 2 := by rw [mul_one, div_le_iff₀ pos]; linarith
        · change 0 ≤ 2 / (1 - ⟪v,x⟫_ℝ)
          exact div_nonneg (by norm_num) (by linarith)
      · exact congrArg Subtype.val (stereo_left_inv hv (x := z) ne)
    apply lt_of_le_of_lt (measure_mono sub)
    apply lt_of_le_of_lt (hC.hausdorffMeasure_image_le (Nat.cast_nonneg n))
    rw [ENNReal.rpow_natCast]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) bounded
  rcases (sphere (0:E) 1).eq_empty_or_nonempty with he | ⟨v,hv⟩
  · simp [he]
  have hvn := mem_sphere_zero_iff_norm.mp hv
  have sub : sphere (0:E) 1 ⊆ hemi v ∪ hemi (-v) := by
    intro x h
    rcases le_total ⟪v,x⟫_ℝ 0 with hl | hr
    · exact Or.inl ⟨h,hl⟩
    · exact Or.inr ⟨h,by simpa using hr⟩
  exact (measure_mono sub).trans_lt ((measure_union_le _ _).trans_lt
    (ENNReal.add_lt_top.mpr ⟨half v hvn,half (-v) (by simpa using hvn)⟩))

end MO327324Cover
#print axioms MO327324Cover.finite_disjoint_balls
#print axioms MO327324Cover.sphere_hausdorffMeasure_lt_top

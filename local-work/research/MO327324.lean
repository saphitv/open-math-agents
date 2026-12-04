import Mathlib

/-!
# Cups in a bounded strictly convex domain

Source: https://mathoverflow.net/questions/327324
Credit: @saphitv

The author confirms boundedness in the comments. Surface measure is
(n−1)-dimensional Hausdorff measure. Strict convexity is imposed on the
closure so that a nontrivial boundary segment is excluded. The final clause
asks for a counterexample to the extension to arbitrary convex domains.
-/

namespace OMA.S_mo_327324

open Set Metric MeasureTheory

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A nonempty connected component left after an affine hyperplane is removed. -/
def IsCup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (D C : Set E) : Prop :=
  ∃ (l : E →L[ℝ] ℝ) (t : ℝ) (x : E), l ≠ 0 ∧ x ∈ closure D ∧ l x ≠ t ∧
    C = connectedComponentIn (closure D ∩ {y | l y ≠ t}) x

/-- Disjoint cups avoid the protected compact set and cover all but an arbitrarily
small amount of the boundary surface measure. -/
def CanPeel {n : ℕ} (D : Set (Space n)) : Prop :=
  ∀ (K : Set (Space n)), IsCompact K → K ⊆ D → ∀ ε : ℝ, 0 < ε →
    ∃ (m : ℕ) (C : Fin m → Set (Space n)),
      (∀ i, IsCup D (C i) ∧ Disjoint (C i) K) ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      Measure.hausdorffMeasure ((n : ℝ) - 1) (frontier D \ ⋃ i, C i) < ENNReal.ofReal ε

end OMA.S_mo_327324

namespace OMA.S_mo_327324

open Set Metric MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem component_pos {S : Set E} (hS : Convex ℝ S) (l : E →L[ℝ] ℝ)
    {t : ℝ} {x : E} (hx : x ∈ S) (hxt : t < l x) :
    connectedComponentIn (S ∩ {y | l y ≠ t}) x = S ∩ {y | t < l y} := by
  let U := S ∩ {y | l y ≠ t}
  have memx : x ∈ U := ⟨hx,hxt.ne'⟩
  apply le_antisymm
  · intro y hy
    have hyU := connectedComponentIn_subset U x hy
    refine ⟨hyU.1,?_⟩
    change t < l y
    by_contra! hle
    obtain ⟨p,hp,he⟩ := isPreconnected_connectedComponentIn.intermediate_value
      hy (mem_connectedComponentIn memx) l.continuous.continuousOn (show t ∈ Icc (l y) (l x) from ⟨hle,hxt.le⟩)
    exact (connectedComponentIn_subset U x hp).2 he
  · apply (hS.inter (convex_halfSpace_gt l.toLinearMap.isLinear _)).isPreconnected.subset_connectedComponentIn
      (show x ∈ S ∩ {y | t < l y} from ⟨hx,hxt⟩)
    exact fun _ hy => ⟨hy.1,hy.2.ne'⟩

/-- For a convex domain the connected components in the definition of a cup
are precisely the nonempty intersections with an open halfspace. -/
theorem isCup_iff_halfspace {D C : Set E} (hD : Convex ℝ D) :
    IsCup D C ↔ ∃ (l : E →L[ℝ] ℝ) (t : ℝ), l ≠ 0 ∧ C.Nonempty ∧
      C = closure D ∩ {y | t < l y} := by
  constructor
  · rintro ⟨l,t,x,hl,hx,hxt,rfl⟩
    have hn := connectedComponentIn_nonempty_iff.mpr
      (show x ∈ closure D ∩ {y | l y ≠ t} from ⟨hx,hxt⟩)
    rcases lt_or_gt_of_ne hxt with h | h
    · refine ⟨-l,-t,neg_ne_zero.mpr hl,hn,?_⟩
      have eq : {y | l y ≠ t} = {y | (-l) y ≠ -t} := by ext y; simp
      rw [eq]
      exact component_pos hD.closure (-l) hx (by simpa using h)
    · exact ⟨l,t,hl,hn,component_pos hD.closure l hx h⟩
  · rintro ⟨l,t,hl,⟨x,hx⟩,rfl⟩
    exact ⟨l,t,x,hl,hx.1,hx.2.ne', (component_pos hD.closure l hx.1 hx.2).symm⟩

end OMA.S_mo_327324
#print axioms OMA.S_mo_327324.isCup_iff_halfspace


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


/-! The trace on the unit sphere of a halfspace cup of the closed unit ball. -/
namespace MO327324Round

open Metric Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The open halfspace corresponding to a chordal radius on the sphere. -/
def cap (u : E) (r : ℝ) : Set E :=
  closedBall 0 1 ∩ {x | 1 - r ^ 2 / 2 < ⟪u,x⟫}

theorem cap_subset_ball {u : E} (hu : u ∈ sphere 0 1) {r : ℝ} (hr : 0 < r) :
    cap u r ⊆ ball u r := by
  intro x hx
  obtain ⟨hxb,hinner⟩ := hx
  have hxu : ‖x‖ ≤ 1 := by simpa [mem_closedBall] using hxb
  have hun : ‖u‖ = 1 := by simpa [mem_sphere] using hu
  change 1 - r ^ 2 / 2 < ⟪u,x⟫ at hinner
  have hd := norm_sub_sq_real u x
  rw [hun] at hd
  rw [mem_ball,dist_comm,dist_eq_norm]
  nlinarith [sq_le_sq' (by linarith [norm_nonneg x] : -(1:ℝ) ≤ ‖x‖) hxu, norm_nonneg (u-x)]

theorem mem_cap_iff_on_sphere {u x : E} (hu : u ∈ sphere 0 1) (hx : x ∈ sphere 0 1)
    {r : ℝ} (hr : 0 < r) : x ∈ cap u r ↔ x ∈ ball u r := by
  refine ⟨fun h => cap_subset_ball hu hr h,fun hb => ⟨sphere_subset_closedBall hx,?_⟩⟩
  have hx' : ‖x‖ = 1 := by simpa [mem_sphere] using hx
  have hu' : ‖u‖ = 1 := by simpa [mem_sphere] using hu
  rw [mem_ball,dist_comm,dist_eq_norm] at hb
  have hd := norm_sub_sq_real u x
  rw [hx',hu'] at hd
  change 1-r^2/2 < ⟪u,x⟫
  nlinarith [sq_lt_sq' (by linarith [norm_nonneg (u-x)] : -r < ‖u-x‖) hb]

theorem cap_nonempty {u : E} (hu : u ∈ sphere 0 1) {r : ℝ} (hr : 0 < r) :
    (cap u r).Nonempty :=
  ⟨u,(mem_cap_iff_on_sphere hu hu hr).mpr (mem_ball_self hr)⟩

/-- A common radius keeps every cap away from the protected compact subset. -/
theorem exists_safe_radius {K : Set E} (hK : IsCompact K) (hinside : K ⊆ ball 0 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ u ∈ sphere (0:E) 1, ∀ r : ℝ, 0 < r → r < κ → Disjoint (cap u r) K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1,zero_lt_one,fun _ _ _ _ _ => disjoint_empty _⟩
  obtain ⟨y,hy,hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  have hyn : ‖y‖ < 1 := by simpa [mem_ball] using hinside hy
  refine ⟨1 - ‖y‖,sub_pos.mpr hyn,?_⟩
  intro u hu r hr hκ
  apply disjoint_left.mpr
  intro x hcap hxK
  have hb := cap_subset_ball hu hr hcap
  have hun : ‖u‖ = 1 := by simpa [mem_sphere] using hu
  rw [mem_ball,dist_comm,dist_eq_norm] at hb
  have tri := norm_add_le (u-x) x
  rw [sub_add_cancel,hun] at tri
  have hxy : ‖x‖ ≤ ‖y‖ := hmax hxK
  linarith

/-- Transfer a finite disjoint ball cover to halfspace cups, preserving its exact uncovered set. -/
theorem uncovered_eq {t : Finset E} {r : E → ℝ} (hu : (↑t : Set E) ⊆ sphere 0 1)
    (hr : ∀ u ∈ t, 0 < r u) :
    sphere (0:E) 1 \ (⋃ u ∈ t, cap u (r u)) = sphere 0 1 \ (⋃ u ∈ t, ball u (r u)) := by
  ext x
  simp only [mem_sdiff,mem_iUnion,exists_prop]
  exact and_congr_right fun hx => not_congr <| exists_congr fun u =>
    and_congr_right fun ht => mem_cap_iff_on_sphere (hu ht) hx (hr u ht)

private theorem disjoint_caps {t : Finset E} {r : E → ℝ} (hu : (↑t : Set E) ⊆ sphere 0 1)
    (hr : ∀ u ∈ t, 0 < r u)
    (hd : (↑t : Set E).PairwiseDisjoint (fun u => ball u (r u))) :
    (↑t : Set E).PairwiseDisjoint (fun u => cap u (r u)) :=
  hd.mono_on fun u h => cap_subset_ball (hu h) (hr u h)

variable [MeasurableSpace E]

/-- The covering hypothesis follows from the finite-dimensional Besicovitch theorem for finite Borel measures. -/
theorem round_ball_of_cover (μ : Measure E) {K : Set E} (hK : IsCompact K)
    (hinside : K ⊆ ball 0 1) {ε : ℝ≥0∞}
    (cover : ∀ κ : ℝ, 0 < κ → ∃ (t : Finset E) (r : E → ℝ),
      (↑t : Set E) ⊆ sphere 0 1 ∧ (∀ u ∈ t, 0 < r u ∧ r u < κ) ∧
      (↑t : Set E).PairwiseDisjoint (fun u => ball u (r u)) ∧
      μ (sphere 0 1 \ ⋃ u ∈ t, ball u (r u)) < ε) :
    ∃ (t : Finset E) (r : E → ℝ), (↑t : Set E) ⊆ sphere 0 1 ∧
      (∀ u ∈ t, 0 < r u ∧ Disjoint (cap u (r u)) K) ∧
      (↑t : Set E).PairwiseDisjoint (fun u => cap u (r u)) ∧
      μ (sphere 0 1 \ ⋃ u ∈ t, cap u (r u)) < ε := by
  obtain ⟨κ,hκ,hsafe⟩ := exists_safe_radius hK hinside
  obtain ⟨t,r,hu,hr,hd,hm⟩ := cover κ hκ
  refine ⟨t,r,hu,fun u h => ⟨(hr u h).1,hsafe u (hu h) _ (hr u h).1 (hr u h).2⟩,
    disjoint_caps hu (fun u h => (hr u h).1) hd,?_⟩
  rwa [uncovered_eq hu (fun u h => (hr u h).1)]

/-- Every Borel measure of finite mass on the unit sphere can be approximated
by disjoint cups that avoid any prescribed compact set in the open ball. -/
theorem round_ball [FiniteDimensional ℝ E] [BorelSpace E]
    (μ : Measure E) (hfin : μ (sphere (0:E) 1) ≠ ∞) {K : Set E}
    (hK : IsCompact K) (hinside : K ⊆ ball 0 1) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (t : Finset E) (r : E → ℝ), (↑t : Set E) ⊆ sphere 0 1 ∧
      (∀ u ∈ t, 0 < r u ∧ Disjoint (cap u (r u)) K) ∧
      (↑t : Set E).PairwiseDisjoint (fun u => cap u (r u)) ∧
      μ (sphere 0 1 \ ⋃ u ∈ t, cap u (r u)) < ε := by
  have : IsFiniteMeasure (μ.restrict (sphere (0:E) 1)) := isFiniteMeasure_restrict.mpr hfin
  apply round_ball_of_cover μ hK hinside
  intro κ hκ
  obtain ⟨t,r,hu,hr,hd,hm⟩ :=
    MO327324Cover.finite_disjoint_balls (μ.restrict (sphere (0:E) 1))
      Metric.isClosed_sphere.measurableSet hκ hε
  refine ⟨t,r,hu,hr,hd,?_⟩
  rwa [Measure.restrict_apply' Metric.isClosed_sphere.measurableSet,inter_eq_left.mpr sdiff_subset] at hm

theorem round_ball_hausdorff [FiniteDimensional ℝ E] [BorelSpace E] {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) {K : Set E}
    (hK : IsCompact K) (hinside : K ⊆ ball 0 1) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (t : Finset E) (r : E → ℝ), (↑t : Set E) ⊆ sphere 0 1 ∧
      (∀ u ∈ t, 0 < r u ∧ Disjoint (cap u (r u)) K) ∧
      (↑t : Set E).PairwiseDisjoint (fun u => cap u (r u)) ∧
      Measure.hausdorffMeasure (n : ℝ) (sphere (0:E) 1 \ ⋃ u ∈ t, cap u (r u)) < ε :=
  round_ball _ (MO327324Cover.sphere_hausdorffMeasure_lt_top hdim).ne hK hinside hε

end MO327324Round
#print axioms MO327324Round.round_ball_hausdorff


namespace OMA.S_mo_327324

open Metric Set MeasureTheory
open scoped RealInnerProductSpace ENNReal

theorem canPeel_unitBall (n : ℕ) : CanPeel (ball (0 : Space (n+1)) 1) := by
  classical
  intro K hK hin ε hε
  obtain ⟨t,r,hu,hr,hd,hm⟩ := MO327324Round.round_ball_hausdorff (n := n)
    (by simp [Space]) hK hin (ENNReal.ofReal_pos.mpr hε)
  let e := (Fintype.equivFin t).symm
  let cap (u : Space (n+1)) := MO327324Round.cap u (r u)
  refine ⟨Fintype.card t,fun i => cap (e i),?_,?_,?_⟩
  · intro i
    let u := (e i).val
    have hut : u ∈ t := (e i).property
    have hus := hu hut
    have hun : ‖u‖ = 1 := by simpa [mem_sphere] using hus
    refine ⟨(isCup_iff_halfspace (convex_ball 0 1)).mpr
      ⟨innerSL ℝ u,1-(r u)^2/2,?_,MO327324Round.cap_nonempty hus (hr u hut).1,?_⟩,(hr u hut).2⟩
    · intro hz
      have hh := congrArg (fun f : Space (n+1) →L[ℝ] ℝ => f u) hz
      simp [innerSL_apply_apply,hun] at hh
    · rw [closure_ball 0 one_ne_zero]
      rfl
  · intro i j hij
    exact hd (e i).property (e j).property
      (fun hh => hij (e.injective (Subtype.ext hh)))
  · have heq : (⋃ i, cap (e i).val) = ⋃ u ∈ t, cap u := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        exact mem_iUnion₂.mpr ⟨(e i).val,(e i).property,hi⟩
      · intro hx
        obtain ⟨u,hu,hx⟩ := mem_iUnion₂.mp hx
        obtain ⟨i,hi⟩ := e.surjective ⟨u,hu⟩
        exact mem_iUnion.mpr ⟨i,by simpa only [hi] using hx⟩
    rw [frontier_ball 0 one_ne_zero, heq]
    simpa [Nat.cast_add,cap] using hm

end OMA.S_mo_327324
#print axioms OMA.S_mo_327324.canPeel_unitBall


namespace OMA.S_mo_327324

open Set Metric MeasureTheory
open scoped ENNReal NNReal

/-- Translating or applying a nonsingular linear map preserves the peeling property. -/
theorem canPeel_affineImage {n : ℕ} (hn : 0 < n) {D : Set (Space n)}
    (hconv : Convex ℝ D) (h : CanPeel D) (A : Space n ≃L[ℝ] Space n) (b : Space n) :
    CanPeel ((fun x => A x + b) '' D) := by
  let e : Space n ≃ₜ Space n := A.toHomeomorph.trans (Homeomorph.addRight b)
  have he (x : Space n) : e x = A x + b := rfl
  change CanPeel (e '' D)
  have image_conv : Convex ℝ (e '' D) := by
    change Convex ℝ ((fun x => A x + b) '' D)
    simpa [Set.image_image, add_comm] using (hconv.linear_image A.toLinearMap).translate b
  have image_cup {C : Set (Space n)} (hc : IsCup D C) : IsCup (e '' D) (e '' C) := by
    obtain ⟨l,t,hl,hne,hC⟩ := (isCup_iff_halfspace hconv).mp hc
    let L := l.comp A.symm.toContinuousLinearMap
    have happ (x : Space n) : L (e x) = l x + L b := by simp [L,he]
    refine (isCup_iff_halfspace image_conv).mpr ⟨L,t+L b,?_,hne.image e,?_⟩
    · intro hz
      apply hl
      ext x
      have hh := DFunLike.congr_fun hz (A x)
      simpa [L] using hh
    · ext y
      obtain ⟨x,rfl⟩ := e.surjective y
      rw [← e.image_closure]
      simp only [e.injective.mem_set_image, Set.mem_inter_iff, Set.mem_ofPred_eq, happ,
        add_lt_add_iff_right,hC]
  intro K hK hin ε hε
  let k := ‖(A : Space n →L[ℝ] Space n)‖₊
  have lip : LipschitzWith k e := by
    change LipschitzWith k ((fun y => y + b) ∘ A)
    simpa! only [one_mul] using (isometry_add_right b).lipschitz.comp A.lipschitz
  let d : ℝ := n - 1
  have hd : 0 ≤ d := by dsimp [d]; exact sub_nonneg.mpr (by exact_mod_cast hn)
  have ha : (k : ℝ≥0∞)^d ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg hd ENNReal.coe_ne_top).ne
  obtain ⟨c,hc,hsmall⟩ := ENNReal.exists_pos_mul_lt ha (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨r,hr,hrc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hc
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  obtain ⟨m,C,hC,hdisj,hcov⟩ := h (e ⁻¹' K) (e.isCompact_preimage.mpr hK)
    (fun x hx => e.injective.mem_set_image.mp (hin hx)) r hr'
  refine ⟨m,fun i => e '' C i,?_,?_,?_⟩
  · intro i
    refine ⟨image_cup (hC i).1,Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨x,hx,rfl⟩ hk
    exact Set.disjoint_left.mp (hC i).2 hx hk
  · intro i j hij
    exact Set.disjoint_left.mpr (by
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hxy⟩
      exact Set.disjoint_left.mp (hdisj hij) hx (e.injective hxy ▸ hy))
  · have image_diff :
        e '' (frontier D \ ⋃ i, C i) = frontier (e '' D) \ ⋃ i, e '' C i := by
      rw [Set.image_sdiff e.injective, e.image_frontier, Set.image_iUnion]
    rw [← image_diff]
    refine (lip.hausdorffMeasure_image_le hd _).trans_lt ?_
    calc
      _ ≤ (k : ℝ≥0∞)^d * c := by
        gcongr
        exact hcov.le.trans (by simpa using hrc.le)
      _ < _ := by simpa [mul_comm] using hsmall

end OMA.S_mo_327324
#print axioms OMA.S_mo_327324.canPeel_affineImage


namespace OctaCups
open Set MeasureTheory
open scoped ENNReal NNReal BigOperators

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Facet := Fin 3 → Bool
abbrev Vertex := Fin 3 × Bool
def sg : Bool → ℝ | true => 1 | false => -1
def weight (x : E) : ℝ := ∑ j, |x j|
def body : Set E := {x | weight x ≤ 1}
def core : Set E := {x | weight x ≤ 3/4}
def patch (b : Facet) : Set E := {x | weight x = 1 ∧ ∀ j, 1/4 < sg (b j) * x j}
noncomputable def vertex (v : Vertex) : E := sg v.2 • (EuclideanSpace.basisFun (Fin 3) ℝ v.1)
def cut (f : E →L[ℝ] ℝ) (t : ℝ) : Set E := {x | x ∈ body ∧ t < f x}

private theorem abs_sg (b : Bool) : |sg b| = 1 := by cases b <;> norm_num [sg]
private theorem sq_sg (b : Bool) : sg b * sg b = 1 := by cases b <;> norm_num [sg]

theorem vertex_mem_body (v : Vertex) : vertex v ∈ body := by
  change ∑ j, |(sg v.2 • (EuclideanSpace.basisFun (Fin 3) ℝ v.1)) j| ≤ 1
  simp [EuclideanSpace.basisFun_apply,EuclideanSpace.single, PiLp.single_apply,
    PiLp.smul_apply,apply_ite abs,abs_sg]

theorem cut_has_vertex (f : E →L[ℝ] ℝ) (t : ℝ) (h : (cut f t).Nonempty) :
    ∃ v, vertex v ∈ cut f t := by
  obtain ⟨x,hx,hfx⟩ := h
  by_contra! hn
  let B := EuclideanSpace.basisFun (Fin 3) ℝ
  have HB (j : Fin 3) : |f (B j)| ≤ t := by
    have hg (b : Bool) : f (vertex (j,b)) ≤ t :=
      le_of_not_gt fun hh => hn (j,b) ⟨vertex_mem_body _,hh⟩
    have hp := hg true
    have hm := hg false
    simp [vertex,sg] at hp hm
    rw [show B j = EuclideanSpace.single j 1 from EuclideanSpace.basisFun_apply ..]
    exact abs_le.mpr ⟨by linarith, hp⟩
  have ht : 0 ≤ t := (abs_nonneg _).trans (HB 0)
  have he : ∑ j, x j • B j = x := by
    simpa only [B,EuclideanSpace.basisFun_repr] using B.sum_repr x
  have upper : f x ≤ weight x * t := calc
    f x = ∑ j, x j * f (B j) := by conv_lhs => rw [← he]; simp
    _ ≤ ∑ j, |x j| * t := Finset.sum_le_sum fun j _ =>
      (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (HB j) (abs_nonneg _)))
    _ = _ := (Finset.sum_mul ..).symm
  have hb : weight x ≤ 1 := hx
  exact hfx.not_ge (upper.trans (by nlinarith))

private theorem opposite (s t : Bool) (hne : s ≠ t) {x y : ℝ}
    (hx : 1/4 < sg s * x) (hy : 1/4 < sg t * y) :
    |x+y| ≤ |x| + |y| - 1/2 := by
  cases s <;> cases t <;> simp_all [sg] <;>
    rw [abs_le] <;> constructor <;> linarith [le_abs_self x, neg_le_abs x, le_abs_self y, neg_le_abs y]

theorem cross_midpoint {a b : Facet} (h : a ≠ b) {x y : E}
    (hx : x ∈ patch a) (hy : y ∈ patch b) : (1/2 : ℝ) • (x+y) ∈ core := by
  obtain ⟨j,hj⟩ : ∃ j, a j ≠ b j := by simpa [funext_iff] using h
  have hj' := opposite _ _ hj (hx.2 j) (hy.2 j)
  have bounds (i : Fin 3) : |x i + y i| ≤ |x i| + |y i| - (if i=j then 1/2 else 0) := by
    by_cases hi : i=j
    · simpa [hi] using hj'
    · simpa [hi] using abs_add_le (x i) (y i)
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bounds i)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,
    if_true] at sum
  change (∑ i, |((1/2:ℝ) • (x+y)) i|) ≤ 3/4
  simp only [PiLp.smul_apply, PiLp.add_apply,smul_eq_mul,abs_mul,
    abs_of_nonneg (show 0 ≤ (1/2:ℝ) by norm_num),← Finset.mul_sum]
  have hx' := hx.1
  have hy' := hy.1
  change ∑ i, |x i| = 1 at hx'
  change ∑ i, |y i| = 1 at hy'
  linarith

theorem missed_patch {ι : Type*} (f : ι → E →L[ℝ] ℝ) (t : ι → ℝ)
    (sep : Pairwise fun i j => Disjoint (cut (f i) (t i)) (cut (f j) (t j)))
    (avoid : ∀ i, Disjoint (cut (f i) (t i)) core) :
    ∃ a, Disjoint (patch a) (⋃ i, cut (f i) (t i)) := by
  classical
  by_contra! h
  have witness (a : Facet) : ∃ i x, x ∈ patch a ∧ x ∈ cut (f i) (t i) := by
    obtain ⟨x,hx,hU⟩ := Set.not_disjoint_iff.mp (h a)
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hU
    exact ⟨i,x,hx,hi⟩
  choose idx x hp hc using witness
  choose v hv using fun a => cut_has_vertex _ _ ⟨x a,hc a⟩
  have inj : Function.Injective v := by
    intro a b he
    have hi : idx a = idx b := by
      by_contra hn
      exact Set.disjoint_left.mp (sep hn) (hv a) (he ▸ hv b)
    by_contra hn
    have hc' : x b ∈ cut (f (idx a)) (t (idx a)) := hi ▸ hc b
    have hm := cross_midpoint hn (hp a) (hp b)
    apply Set.disjoint_left.mp (avoid (idx a)) _ hm
    constructor
    · change weight _ ≤ 1
      exact (show weight _ ≤ 3/4 from hm).trans (by norm_num)
    · have ha := (hc a).2
      have hb := hc'.2
      simp only [map_smul,map_add,smul_eq_mul]
      linarith
  have card := Fintype.card_le_of_injective v inj
  norm_num [Facet,Vertex,Fintype.card_fun] at card

def flatten (x : E) : ℝ × ℝ := (|x 0|, |x 1|)

private theorem flatten_lip : LipschitzWith 1 flatten := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [flatten,Prod.dist_eq,NNReal.coe_one,one_mul,max_le_iff]
  exact ⟨(dist_norm_norm_le (x 0) (y 0)).trans (PiLp.dist_apply_le x y 0),
    (dist_norm_norm_le (x 1) (y 1)).trans (PiLp.dist_apply_le x y 1)⟩

def square : Set (ℝ × ℝ) := Ioo (3/10) (1/3) ×ˢ Ioo (3/10) (1/3)

theorem square_image (b : Facet) : square ⊆ flatten '' patch b := by
  rintro ⟨u,v⟩ ⟨hu,hv⟩
  obtain ⟨hu,hu'⟩ := hu
  obtain ⟨hv,hv'⟩ := hv
  let w := 1-u-v
  have h1 : 0 < u := by linarith
  have h2 : 0 < v := by linarith
  have h3 : 1/4 < w := by dsimp [w]; linarith
  let x : E := WithLp.toLp 2 ![sg (b 0)*u, sg (b 1)*v, sg (b 2)*w]
  refine ⟨x,⟨?_,?_⟩,?_⟩
  · simp [weight,x,Fin.sum_univ_three,abs_mul,abs_sg,abs_of_pos h1,abs_of_pos h2,
      abs_of_pos (show 0 < w by linarith),w]
  · intro j
    fin_cases j <;> simp [x,← mul_assoc,sq_sg] <;> linarith
  · simp [flatten,x,abs_mul,abs_sg,abs_of_pos h1,abs_of_pos h2]

theorem patch_area (b : Facet) : ENNReal.ofReal (1/900) ≤ μH[2] (patch b) := by
  have h := (measure_mono (μ := μH[2]) (square_image b)).trans
    (flatten_lip.hausdorffMeasure_image_le (d := 2) (by norm_num) (patch b))
  rw [hausdorffMeasure_prod_real] at h
  rw [square, Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/3-3/10),
    show ((1:ℝ)/3-3/10)* (1/3-3/10) = 1/900 by norm_num] at h
  simpa only [ENNReal.coe_one,ENNReal.one_rpow,one_mul] using h


theorem missed_area {ι : Type*} (f : ι → E →L[ℝ] ℝ) (t : ι → ℝ)
    (sep : Pairwise fun i j => Disjoint (cut (f i) (t i)) (cut (f j) (t j)))
    (avoid : ∀ i, Disjoint (cut (f i) (t i)) core) :
    ENNReal.ofReal (1/900) ≤ μH[2] ({x : E | weight x = 1} \ ⋃ i, cut (f i) (t i)) := by
  obtain ⟨a,ha⟩ := missed_patch f t sep avoid
  exact (patch_area a).trans (measure_mono fun x hx => ⟨hx.1,fun h => Set.disjoint_left.mp ha hx h⟩)

def domain : Set E := {x | weight x < 1}

private theorem weight_cont : Continuous weight := by
  unfold weight
  fun_prop

private theorem weight_smul (r : ℝ) (x : E) : weight (r • x) = |r| * weight x := by
  simp [weight, PiLp.smul_apply,abs_mul,Finset.mul_sum]

private theorem weight_add (x y : E) : weight (x+y) ≤ weight x + weight y := by
  simp only [weight,PiLp.add_apply,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => abs_add_le _ _)

private theorem norm_le_weight (x : E) : ‖x‖ ≤ weight x := by
  let B := EuclideanSpace.basisFun (Fin 3) ℝ
  have he : ∑ j, x j • B j = x := by
    simpa only [B,EuclideanSpace.basisFun_repr] using B.sum_repr x
  calc
    _ = ‖∑ j, x j • B j‖ := congrArg norm he.symm
    _ ≤ ∑ j, ‖x j • B j‖ := norm_sum_le _ _
    _ = _ := by simp [B,weight,norm_smul]

theorem open_domain : IsOpen domain := isOpen_lt weight_cont continuous_const

theorem convex_domain : Convex ℝ domain := by
  intro x hx y hy a b ha hb hab
  change weight x < 1 at hx
  change weight y < 1 at hy
  change weight (a • x + b • y) < 1
  have h := weight_add (a • x) (b • y)
  rw [weight_smul,weight_smul,abs_of_nonneg ha,abs_of_nonneg hb] at h
  apply h.trans_lt
  rcases eq_or_lt_of_le ha with e | e
  · rw [← e] at hab ⊢
    simp only [zero_add,zero_mul] at hab ⊢
    simpa [hab] using hy
  · nlinarith [mul_pos e (sub_pos.mpr hx),mul_nonneg hb (sub_nonneg.mpr hy.le)]

theorem compact_core : IsCompact core := by
  apply (isCompact_closedBall (0:E) (3/4)).of_isClosed_subset
    (isClosed_le weight_cont continuous_const)
  intro x hx
  simpa only [Metric.mem_closedBall,dist_zero_right] using (norm_le_weight x).trans hx

theorem core_inside : core ⊆ domain := fun _ hx => (show _ ≤ (3/4:ℝ) from hx).trans_lt (by norm_num)

theorem bounded_domain : Bornology.IsBounded domain := by
  apply (Metric.isBounded_closedBall (x := (0 : E)) (r := 1)).subset
  intro x hx
  simpa only [Metric.mem_closedBall,dist_zero_right] using (norm_le_weight x).trans (show weight x < 1 from hx).le

theorem closure_domain : closure domain = body := by
  apply Set.Subset.antisymm
  · exact closure_minimal (t := body) (s := domain) (fun x hx => (show weight x < 1 from hx).le)
      (isClosed_le weight_cont continuous_const)
  intro x hx
  have hlim : (1:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by rw [closure_Ioo (by norm_num)]; exact ⟨zero_le_one, le_rfl⟩
  have h := map_mem_closure (f := fun r : ℝ => r • x) (continuous_id.smul continuous_const) hlim
    (t := domain) (by
      intro r hr
      change weight (r • x) < 1
      rw [weight_smul,abs_of_pos hr.1]
      have hb : weight x ≤ 1 := hx
      nlinarith [mul_nonneg hr.1.le (sub_nonneg.mpr hb), hr.2])
  simpa only [one_smul] using h

theorem frontier_domain : frontier domain = {x : E | weight x = 1} := by
  rw [frontier, open_domain.interior_eq,closure_domain]
  ext x
  change (weight x ≤ 1 ∧ ¬ weight x < 1) ↔ weight x = 1
  exact ⟨fun h => le_antisymm h.1 (le_of_not_gt h.2),by rintro h; simp [h]⟩

end OctaCups
#print axioms OctaCups.missed_area
#print axioms OctaCups.frontier_domain


namespace OctaCups
open OMA.S_mo_327324 Set MeasureTheory

theorem not_canPeel_domain : ¬ CanPeel domain := by
  intro peel
  obtain ⟨m,C,hC,hd,harea⟩ := peel core compact_core core_inside (1/900) (by norm_num)
  choose f t _ _ eq using fun i => (isCup_iff_halfspace convex_domain).mp (hC i).1
  have H (i : Fin m) : C i = cut (f i) (t i) := by
    rw [eq i,closure_domain]
    rfl
  have lower := missed_area f t (fun {i j} hij => by simpa only [← H] using hd hij)
    (fun i => by simpa only [← H] using (hC i).2)
  rw [frontier_domain] at harea
  simp_rw [← H] at lower
  norm_num at harea lower
  exact harea.not_ge lower

theorem exists_convex_counterexample :
    ∃ (n : ℕ) (D : Set (Space n)), 0 < n ∧ D.Nonempty ∧ IsOpen D ∧
      Bornology.IsBounded D ∧ Convex ℝ D ∧ ¬ CanPeel D := by
  refine ⟨3,domain,by decide,⟨0,?_⟩,open_domain,bounded_domain,convex_domain,not_canPeel_domain⟩
  simp [domain,weight]

end OctaCups
#print axioms OctaCups.exists_convex_counterexample


/-- Every nonsingular affine image of a positive-dimensional Euclidean ball admits peeling. -/
theorem OMA.S_mo_327324.canPeel_ellipsoid (n : ℕ)
    (A : Space (n+1) ≃L[ℝ] Space (n+1)) (b : Space (n+1)) :
    CanPeel ((fun x => A x + b) '' Metric.ball (0 : Space (n+1)) 1) :=
  canPeel_affineImage (Nat.succ_pos n) (convex_ball 0 1) (canPeel_unitBall n) A b

#print axioms OMA.S_mo_327324.canPeel_ellipsoid
#print axioms OctaCups.exists_convex_counterexample

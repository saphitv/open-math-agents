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
      simpa [innerSL_apply_apply,real_inner_self_eq_norm_sq,hun] using hh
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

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
      rw [Set.image_diff e.injective, e.image_frontier, Set.image_iUnion]
    rw [← image_diff]
    refine (lip.hausdorffMeasure_image_le hd _).trans_lt ?_
    calc
      _ ≤ (k : ℝ≥0∞)^d * c := by
        gcongr
        exact hcov.le.trans (by simpa using hrc.le)
      _ < _ := by simpa [mul_comm] using hsmall

end OMA.S_mo_327324
#print axioms OMA.S_mo_327324.canPeel_affineImage

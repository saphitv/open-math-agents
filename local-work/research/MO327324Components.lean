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

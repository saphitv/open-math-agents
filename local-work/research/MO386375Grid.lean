import OMAStatements.S_mo_386375

open MeasureTheory Set
open scoped BigOperators ENNReal
namespace MO386375Finite
open OMA.S_mo_386375
abbrev Cell := ℝ × ℝ
def reg (s : Finset Cell) : Set ℝ := ⋃ p ∈ s, Ioo p.1 p.2
def Good (c : Finset Cell) : Prop :=
  (∀ p ∈ c, 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1) ∧
  (∀ p ∈ c, ∀ q ∈ c, p ≠ q → Disjoint (Ioo p.1 p.2) (Ioo q.1 q.2))
def Fits (c : Finset Cell) (A : Set ℝ) : Prop :=
  ∃ s : Finset Cell, s ⊆ c ∧ A =ᵐ[volume] reg s
noncomputable def rate : ℝ := 1 / 100000

private noncomputable def endpointCells (E : Finset ℝ) : Finset Cell :=
  (E ×ˢ E).filter fun p =>
    0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 ∧ ∀ y ∈ E, ¬ (p.1 < y ∧ y < p.2)

private lemma mem_endpointCells {E : Finset ℝ} {p : Cell} :
    p ∈ endpointCells E ↔ (p.1 ∈ E ∧ p.2 ∈ E) ∧
      0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 ∧ ∀ y ∈ E, ¬ (p.1 < y ∧ y < p.2) := by
  classical
  simp [endpointCells]

private lemma endpointCells_good (E : Finset ℝ) : Good (endpointCells E) := by
  constructor
  · intro p hp
    obtain ⟨_, h0, hlt, h1, _⟩ := mem_endpointCells.mp hp
    exact ⟨h0, hlt, h1⟩
  · intro p hp q hq hpq
    obtain ⟨⟨hpL, hpR⟩, _, _, _, hpGap⟩ := mem_endpointCells.mp hp
    obtain ⟨⟨hqL, hqR⟩, _, _, _, hqGap⟩ := mem_endpointCells.mp hq
    refine Set.disjoint_left.mpr fun x hx hy => hpq (Prod.ext ?_ ?_)
    · apply le_antisymm
      · exact le_of_not_gt fun h => hqGap _ hpL ⟨h, hx.1.trans hy.2⟩
      · exact le_of_not_gt fun h => hpGap _ hqL ⟨h, hy.1.trans hx.2⟩
    · apply le_antisymm
      · exact le_of_not_gt fun h => hpGap _ hqR ⟨hx.1.trans hy.2, h⟩
      · exact le_of_not_gt fun h => hqGap _ hpR ⟨hy.1.trans hx.2, h⟩

private lemma cover_by_endpointCell (E : Finset ℝ) {a b x : ℝ}
    (ha : a ∈ E) (hb : b ∈ E) (h0 : 0 ≤ a) (h1 : b ≤ 1)
    (hx : x ∈ Icc a b) (hxE : x ∉ E) :
    ∃ p ∈ endpointCells E, x ∈ Ioo p.1 p.2 ∧ Ioo p.1 p.2 ⊆ Icc a b := by
  classical
  let L := E.filter fun y => y < x
  let R := E.filter fun y => x < y
  have haL : a ∈ L := Finset.mem_filter.mpr ⟨ha, lt_of_le_of_ne hx.1 (fun e => hxE (e ▸ ha))⟩
  have hbR : b ∈ R := Finset.mem_filter.mpr ⟨hb, lt_of_le_of_ne hx.2 (fun e => hxE (e ▸ hb))⟩
  let l := L.max' ⟨a, haL⟩
  let r := R.min' ⟨b, hbR⟩
  have hl : l ∈ L := L.max'_mem _
  have hr : r ∈ R := R.min'_mem _
  obtain ⟨hlE, hlx⟩ := Finset.mem_filter.mp hl
  obtain ⟨hrE, hxr⟩ := Finset.mem_filter.mp hr
  have hal : a ≤ l := L.le_max' _ haL
  have hrb : r ≤ b := R.min'_le _ hbR
  refine ⟨(l, r), mem_endpointCells.mpr ⟨⟨hlE, hrE⟩, h0.trans hal, hlx.trans hxr, hrb.trans h1, ?_⟩,
    ⟨hlx, hxr⟩, fun y hy => ⟨hal.trans hy.1.le, hy.2.le.trans hrb⟩⟩
  intro y hy hinside
  rcases lt_trichotomy y x with hyx | heq | hxy
  · exact (not_lt_of_ge (L.le_max' y (Finset.mem_filter.mpr ⟨hy, hyx⟩))) hinside.1
  · exact hxE (heq ▸ hy)
  · exact (not_lt_of_ge (R.min'_le y (Finset.mem_filter.mpr ⟨hy, hxy⟩))) hinside.2

theorem exists_grid (F : Finset (Set ℝ)) (hF : ∀ A ∈ F, IsU A) :
    ∃ c, Good c ∧ ∀ A ∈ F, Fits c A := by
  classical
  let parts (A : Set ℝ) : Finset Cell := if h : IsU A then h.choose else ∅
  let allParts := F.biUnion parts
  let E := allParts.image Prod.fst ∪ allParts.image Prod.snd
  refine ⟨endpointCells E, endpointCells_good E, ?_⟩
  intro A hA
  have hU := hF A hA
  have spec : (∀ p ∈ parts A, 0 ≤ p.1 ∧ p.2 ≤ 1) ∧
      A = ⋃ p ∈ parts A, Icc p.1 p.2 := by
    simpa [parts, hU] using hU.choose_spec.2.2
  let s := (endpointCells E).filter fun p => Ioo p.1 p.2 ⊆ A
  refine ⟨s, Finset.filter_subset _ _, ?_⟩
  filter_upwards [E.finite_toSet.countable.ae_notMem volume] with x hx
  apply propext
  constructor
  · intro hxA
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (spec.2 ▸ hxA)
    have hpall : p ∈ allParts := Finset.mem_biUnion.mpr ⟨A, hA, hp⟩
    have hpL : p.1 ∈ E := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hpall)
    have hpR : p.2 ∈ E := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hpall)
    obtain ⟨q, hq, hxq, hsub⟩ := cover_by_endpointCell E hpL hpR
      (spec.1 p hp).1 (spec.1 p hp).2 hxp hx
    have hs : q ∈ s := Finset.mem_filter.mpr ⟨hq, fun y hy => by
      rw [spec.2]
      exact mem_iUnion₂_of_mem hp (hsub hy)⟩
    exact mem_iUnion₂_of_mem hs hxq
  · intro hxs
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hxs
    exact (Finset.mem_filter.mp hq).2 hxq
end MO386375Finite

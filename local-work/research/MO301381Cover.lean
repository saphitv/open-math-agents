import Mathlib

namespace OMA.S_mo_301381

variable {E : Type*} [LinearOrder E]

/-- The members of K are allowed, nonempty subsets of U which cover each
element of U exactly once. -/
def IsExactCover (rows : Finset (Finset E)) (U : Finset E) (K : Finset (Finset E)) : Prop :=
  (∀ r ∈ K, r ∈ rows ∧ r.Nonempty ∧ r ⊆ U) ∧
  ∀ u ∈ U, ∃! r, r ∈ K ∧ u ∈ r

/-- One branch chooses the row of the cover containing the least remaining
element. Removing this row's elements leaves a strictly smaller universe. -/
def coverSearch (rows : Finset (Finset E)) : ℕ → Finset E → Finset (Finset (Finset E))
  | 0, U => if U = ∅ then {∅} else ∅
  | t+1, U =>
    if hu : U.Nonempty then
      (rows.filter (fun r => U.min' hu ∈ r ∧ r ⊆ U)).biUnion fun r =>
        (coverSearch rows t (U \ r)).image (insert r)
    else {∅}

def exactCovers (rows : Finset (Finset E)) (U : Finset E) : Finset (Finset (Finset E)) :=
  coverSearch rows U.card U

omit [LinearOrder E] in
private theorem cover_empty {rows K : Finset (Finset E)} :
    IsExactCover rows ∅ K ↔ K = ∅ := by
  constructor
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    obtain ⟨_, ⟨x,hx⟩, hsub⟩ := h.1 r hr
    exact Finset.notMem_empty x (hsub hx)
  · rintro rfl
    simp [IsExactCover]

private theorem assemble_row {rows K : Finset (Finset E)} {U r : Finset E}
    (hr : r ∈ rows) (hne : r.Nonempty) (hsub : r ⊆ U) (hc : IsExactCover rows (U \ r) K) :
    IsExactCover rows U (insert r K) := by
  obtain ⟨hrows,hcover⟩ := hc
  constructor
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact ⟨hr,hne,hsub⟩
    · obtain ⟨ha,hb,hd⟩ := hrows s hs
      exact ⟨ha,hb,hd.trans Finset.sdiff_subset⟩
  · intro x hx
    by_cases hxr : x ∈ r
    · refine ⟨r, ⟨Finset.mem_insert_self _ _, hxr⟩, ?_⟩
      rintro s ⟨hs,hxs⟩
      rcases Finset.mem_insert.mp hs with h | h
      · exact h
      · exact ((Finset.mem_sdiff.mp ((hrows s h).2.2 hxs)).2 hxr).elim
    · obtain ⟨s,⟨hs,hxs⟩,huniq⟩ := hcover x (Finset.mem_sdiff.mpr ⟨hx,hxr⟩)
      refine ⟨s, ⟨Finset.mem_insert_of_mem hs,hxs⟩, ?_⟩
      rintro b ⟨hb,hxb⟩
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (hxr hxb).elim
      · exact huniq b ⟨hb,hxb⟩

private theorem remove_row {rows K : Finset (Finset E)} {U r : Finset E}
    (hc : IsExactCover rows U K) (hr : r ∈ K) :
    IsExactCover rows (U \ r) (K.erase r) := by
  obtain ⟨hrows,hcover⟩ := hc
  constructor
  · intro s hs
    obtain ⟨hne,hs'⟩ := Finset.mem_erase.mp hs
    obtain ⟨ha,hb,hsub⟩ := hrows s hs'
    refine ⟨ha,hb,fun x hx => Finset.mem_sdiff.mpr ⟨hsub hx,?_⟩⟩
    intro hxr
    exact hne ((hcover x (hsub hx)).unique ⟨hs',hx⟩ ⟨hr,hxr⟩)
  · intro x hx
    obtain ⟨hxu,hxr⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨s,⟨hs,hxs⟩,hu⟩ := hcover x hxu
    have hsr : s ≠ r := by rintro rfl; exact hxr hxs
    refine ⟨s,⟨Finset.mem_erase.mpr ⟨hsr,hs⟩,hxs⟩,?_⟩
    rintro b ⟨hb,hxb⟩
    exact hu b ⟨Finset.mem_of_mem_erase hb,hxb⟩

private theorem mem_coverSearch (t : ℕ) {rows K : Finset (Finset E)} {U : Finset E}
    (hfuel : U.card ≤ t) :
    K ∈ coverSearch rows t U ↔ IsExactCover rows U K := by
  induction t generalizing U K with
  | zero =>
    obtain rfl := Finset.card_eq_zero.mp (Nat.le_zero.mp hfuel)
    simp [coverSearch,cover_empty]
  | succ t ih =>
    by_cases hU : U.Nonempty
    · rw [coverSearch, dif_pos hU]
      constructor
      · intro hk
        obtain ⟨r,hr,hmem⟩ := Finset.mem_biUnion.mp hk
        obtain ⟨hallowed,hp,hsub⟩ := Finset.mem_filter.mp hr
        obtain ⟨K',hk',rfl⟩ := Finset.mem_image.mp hmem
        have hne : r.Nonempty := ⟨_,hp⟩
        have hlt := Finset.card_lt_card (Finset.sdiff_ssubset hsub hne)
        exact assemble_row hallowed hne hsub ((ih (by omega)).mp hk')
      · intro hc
        obtain ⟨r,⟨hr,hp⟩,_⟩ := hc.2 (U.min' hU) (Finset.min'_mem _ _)
        obtain ⟨hallowed,hne,hsub⟩ := hc.1 r hr
        have hlt := Finset.card_lt_card (Finset.sdiff_ssubset hsub hne)
        apply Finset.mem_biUnion.mpr
        refine ⟨r,Finset.mem_filter.mpr ⟨hallowed,hp,hsub⟩,Finset.mem_image.mpr ?_⟩
        exact ⟨K.erase r,(ih (by omega)).mpr (remove_row hc hr), Finset.insert_erase hr⟩
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hU
      simp [coverSearch,cover_empty]

theorem mem_exactCovers {rows K : Finset (Finset E)} {U : Finset E} :
    K ∈ exactCovers rows U ↔ IsExactCover rows U K :=
  mem_coverSearch U.card le_rfl

/-- Each selected row owns a different pivot, so at most |U| rows are selected. -/
theorem exactCover_card_le {rows K : Finset (Finset E)} {U : Finset E}
    (hc : IsExactCover rows U K) : K.card ≤ U.card := by
  let mark (s : K) : E := s.val.min' (hc.1 _ s.property).2.1
  have hmark (s : K) : mark s ∈ s.val := Finset.min'_mem _ _
  let f (s : K) : U := ⟨mark s,(hc.1 _ s.property).2.2 (hmark s)⟩
  apply Finset.card_le_card_of_injective (f := f)
  intro s t heq
  have he : mark s = mark t := congrArg Subtype.val heq
  apply Subtype.ext
  exact (hc.2 (mark s) (f s).property).unique ⟨s.property,hmark s⟩
    ⟨t.property,he ▸ hmark t⟩

end OMA.S_mo_301381
#print axioms OMA.S_mo_301381.mem_exactCovers

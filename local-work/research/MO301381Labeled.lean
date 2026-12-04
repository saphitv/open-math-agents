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

namespace OMA.S_mo_301381

abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Round (n : ℕ) := Finset (Edge n)

def edges (n : ℕ) : Finset (Edge n) := Finset.univ.filter (fun e => e.1 < e.2)

def pairMask {n : ℕ} (f : Fin n → Fin n) : Round n :=
  (edges n).filter (fun e => f e.1 = f e.2)

/-- Each block is named by the first vertex in it. When a vertex is added,
it can join any existing block or start a new block of its own. -/
def partitionCodes : (n : ℕ) → Finset (Fin n → Fin n)
  | 0 => {Fin.elim0}
  | n+1 => (partitionCodes n).biUnion fun c =>
    (insert (Fin.last n) (Finset.univ.image fun i => (c i).castSucc)).image fun t =>
      Fin.lastCases t (fun i => (c i).castSucc)

/-- Possible rounds, represented by their sets of meeting pairs. -/
def rounds (n : ℕ) : Finset (Round n) := (partitionCodes n).image pairMask

private theorem represent_labels {α : Type*} :
    ∀ {n : ℕ} (f : Fin n → α), ∃ c ∈ partitionCodes n, ∀ i j, c i = c j ↔ f i = f j := by
  intro n
  induction n with
  | zero =>
    intro f
    exact ⟨Fin.elim0, Finset.mem_singleton_self _, fun i => i.elim0⟩
  | succ n ih =>
    intro f
    obtain ⟨c, hc, heq⟩ := ih (fun i => f i.castSucc)
    have extend (t : Fin (n+1))
        (ht : t ∈ insert (Fin.last n) (Finset.univ.image fun i => (c i).castSucc))
        (hmatch : ∀ j, t = (c j).castSucc ↔ f (Fin.last n) = f j.castSucc) :
        ∃ d ∈ partitionCodes (n+1), ∀ i j, d i = d j ↔ f i = f j := by
      refine ⟨Fin.lastCases t (fun i => (c i).castSucc), ?_, ?_⟩
      · exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_image_of_mem _ ht⟩
      · intro i j
        refine Fin.lastCases ?_ (fun x => ?_) i <;> refine Fin.lastCases ?_ (fun y => ?_) j
        · simp
        · simpa using hmatch _
        · simpa [eq_comm] using hmatch x
        · simpa using heq x _
    by_cases h : ∃ i : Fin n, f (Fin.last n) = f i.castSucc
    · obtain ⟨i, hi⟩ := h
      apply extend (c i).castSucc (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      intro j
      simpa [hi] using heq i j
    · apply extend (Fin.last n) (Finset.mem_insert_self _ _)
      intro j
      constructor
      · intro hj
        have he := congrArg Fin.val hj
        simp only [Fin.val_last, Fin.val_castSucc] at he
        exact (Nat.ne_of_lt (c j).isLt he.symm).elim
      · intro hj
        exact (h ⟨j,hj⟩).elim

theorem mem_rounds {n : ℕ} {r : Round n} :
    r ∈ rounds n ↔ ∃ f : Fin n → Fin n, pairMask f = r := by
  constructor
  · rintro hr
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hr
    exact ⟨c,hc⟩
  · rintro ⟨f,rfl⟩
    obtain ⟨c,hc,heq⟩ := represent_labels f
    apply Finset.mem_image.mpr
    refine ⟨c,hc,?_⟩
    ext e
    simp [pairMask, heq]

end OMA.S_mo_301381

namespace OMA.S_mo_301381

abbrev Schedule (n : ℕ) := Finset (Round n)

/-- A round is an equality partition, and every pair meets exactly once. -/
def IsKlatsch {n : ℕ} (K : Schedule n) : Prop :=
  (∀ r ∈ K, ∃ f : Fin n → Fin n, pairMask f = r) ∧
  ∀ e ∈ edges n, ∃! r, r ∈ K ∧ e ∈ r

local instance edgeOrder (n : ℕ) : LinearOrder (Edge n) :=
  LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective

/-- An exact cover uses all nonempty rows; the discrete round is independently optional. -/
def labeled (n : ℕ) : Finset (Schedule n) :=
  let X := exactCovers (rounds n) (edges n)
  X ∪ X.image (insert ∅)

private theorem pairMask_id (n : ℕ) : pairMask (id : Fin n → Fin n) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨he, heq⟩ := Finset.mem_filter.mp he
  exact (ne_of_lt (Finset.mem_filter.mp he).2) heq

private theorem klatsch_of_cover {n : ℕ} {K : Schedule n}
    (h : IsExactCover (rounds n) (edges n) K) : IsKlatsch K :=
  ⟨fun r hr => mem_rounds.mp (h.1 r hr).1, h.2⟩

private theorem klatsch_insert_empty {n : ℕ} {K : Schedule n} (h : IsKlatsch K) :
    IsKlatsch (insert ∅ K) := by
  constructor
  · intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact ⟨id,pairMask_id n⟩
    · exact h.1 r hr
  · intro e he
    obtain ⟨r,⟨hr,her⟩,hu⟩ := h.2 e he
    refine ⟨r,⟨Finset.mem_insert_of_mem hr,her⟩,?_⟩
    rintro s ⟨hs,hes⟩
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact (Finset.notMem_empty e hes).elim
    · exact hu s ⟨hs,hes⟩

private theorem klatsch_erase_cover {n : ℕ} {K : Schedule n} (h : IsKlatsch K) :
    IsExactCover (rounds n) (edges n) (K.erase ∅) := by
  constructor
  · intro r hr
    obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hr
    obtain ⟨f,hf⟩ := h.1 r hr
    refine ⟨mem_rounds.mpr ⟨f,hf⟩, Finset.nonempty_iff_ne_empty.mpr hne,?_⟩
    rw [← hf]
    exact Finset.filter_subset _ _
  · intro e he
    obtain ⟨r,⟨hr,her⟩,hu⟩ := h.2 e he
    have hne : r ≠ ∅ := (Finset.nonempty_iff_ne_empty.mp ⟨e,her⟩)
    exact ⟨r, ⟨Finset.mem_erase.mpr ⟨hne,hr⟩,her⟩,
      fun s hs => hu s ⟨Finset.mem_of_mem_erase hs.1, hs.2⟩⟩

theorem mem_labeled {n : ℕ} {K : Schedule n} : K ∈ labeled n ↔ IsKlatsch K := by
  change K ∈ _ ∪ _ ↔ _
  rw [Finset.mem_union]
  constructor
  · rintro (hc | hi)
    · exact klatsch_of_cover (mem_exactCovers.mp hc)
    · obtain ⟨K',hk,rfl⟩ := Finset.mem_image.mp hi
      exact klatsch_insert_empty (klatsch_of_cover (mem_exactCovers.mp hk))
  · intro hK
    have he := mem_exactCovers.mpr (klatsch_erase_cover hK)
    by_cases h : ∅ ∈ K
    · exact Or.inr (Finset.mem_image.mpr ⟨_,he,Finset.insert_erase h⟩)
    · exact Or.inl (by simpa only [Finset.erase_eq_of_notMem h] using he)

theorem klatsch_card_le {n : ℕ} {K : Schedule n} (hK : IsKlatsch K) :
    K.card ≤ (edges n).card + 1 := by
  have he := exactCover_card_le (klatsch_erase_cover hK)
  by_cases h : ∅ ∈ K
  · have hcard := Finset.card_erase_add_one h
    omega
  · rw [Finset.erase_eq_of_notMem h] at he
    omega

end OMA.S_mo_301381

#print axioms OMA.S_mo_301381.mem_labeled
#print axioms OMA.S_mo_301381.klatsch_card_le

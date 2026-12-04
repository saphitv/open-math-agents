import OMAStatements.S_mo_301381

namespace OMA.S_mo_301381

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

section
variable {E : Type*} [LinearOrder E]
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
end

local instance edgeOrderProof (n : ℕ) : LinearOrder (Edge n) := edgeOrder n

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

private theorem moveEdge_one {n : ℕ} (e : Edge n) : moveEdge 1 e = e := by
  rcases e with ⟨i,j⟩
  by_cases h : i < j
  · simp [moveEdge, h, min_eq_left h.le, max_eq_right h.le]
  · simp [moveEdge, h]

private theorem moveEdge_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (e : Edge n) :
    moveEdge (σ * τ) e = moveEdge σ (moveEdge τ e) := by
  rcases e with ⟨i,j⟩
  by_cases h : i < j
  · rcases lt_or_gt_of_ne (τ.injective.ne h.ne) with h' | h'
    · simp [moveEdge, h, h', min_eq_left h'.le, max_eq_right h'.le, Equiv.Perm.mul_apply]
    · simp [moveEdge, h, h', min_eq_right h'.le, max_eq_left h'.le, Equiv.Perm.mul_apply,
        min_comm, max_comm]
  · simp [moveEdge, h]

private theorem moveEdge_inj {n : ℕ} (σ : Equiv.Perm (Fin n)) : Function.Injective (moveEdge σ) := by
  intro i j hij
  have h := congrArg (moveEdge σ⁻¹) hij
  simpa only [← moveEdge_mul, inv_mul_cancel, moveEdge_one] using h

private theorem moveRound_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (r : Round n) :
    moveRound (σ * τ) r = moveRound σ (moveRound τ r) := by
  simp only [moveRound, Finset.image_image, Function.comp_def]
  exact Finset.image_congr fun x _ => moveEdge_mul σ τ x

private theorem moveRound_one {n : ℕ} (r : Round n) : moveRound 1 r = r := by
  rw [moveRound, show moveEdge (1 : Equiv.Perm (Fin n)) = id from funext moveEdge_one, Finset.image_id]

theorem relabel_one {n : ℕ} (K : Schedule n) : relabel 1 K = K := by
  rw [relabel, show moveRound (1 : Equiv.Perm (Fin n)) = id from funext moveRound_one, Finset.image_id]

theorem relabel_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (K : Schedule n) :
    relabel (σ * τ) K = relabel σ (relabel τ K) := by
  simp only [relabel, Finset.image_image, Function.comp_def]
  exact Finset.image_congr fun x _ => moveRound_mul σ τ x

private theorem moveRound_mem {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) (r : Round n) :
    moveEdge σ e ∈ moveRound σ r ↔ e ∈ r := by
  constructor
  · intro he
    obtain ⟨d,hd,hde⟩ := Finset.mem_image.mp he
    simpa only [← moveEdge_inj σ hde] using hd
  · exact Finset.mem_image_of_mem _

private theorem moveEdge_valid {n : ℕ} (σ : Equiv.Perm (Fin n)) {e : Edge n} :
    moveEdge σ e ∈ edges n ↔ e ∈ edges n := by
  rcases e with ⟨i,j⟩
  by_cases h : i < j
  · rcases lt_or_gt_of_ne (σ.injective.ne h.ne) with h' | h'
    · simp [moveEdge, edges, h, h', min_eq_left h'.le, max_eq_right h'.le]
    · simp [moveEdge, edges, h, h', min_eq_right h'.le, max_eq_left h'.le]
  · simp [moveEdge, edges, h]

private theorem moveEdge_pairMask {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → Fin n)
    (e : Edge n) : moveEdge σ e ∈ pairMask (f ∘ σ.symm) ↔ e ∈ pairMask f := by
  rcases e with ⟨i,j⟩
  by_cases h : i < j
  · rcases lt_or_gt_of_ne (σ.injective.ne h.ne) with h' | h'
    · simp [pairMask, edges, moveEdge, h, h', min_eq_left h'.le, max_eq_right h'.le]
    · simp [pairMask, edges, moveEdge, h, h', min_eq_right h'.le, max_eq_left h'.le, eq_comm]
  · simp [pairMask, edges, moveEdge, h]

private theorem moveRound_mask {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → Fin n) :
    moveRound σ (pairMask f) = pairMask (f ∘ σ.symm) := by
  ext e
  obtain ⟨e,rfl⟩ : ∃ d, moveEdge σ d = e := ⟨moveEdge σ⁻¹ e, by
    simp only [← moveEdge_mul, mul_inv_cancel, moveEdge_one]⟩
  rw [moveRound_mem, moveEdge_pairMask]

theorem isKlatsch_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) {K : Schedule n}
    (hK : IsKlatsch K) : IsKlatsch (relabel σ K) := by
  constructor
  · intro r hr
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨f,rfl⟩ := hK.1 t ht
    exact ⟨_,(moveRound_mask σ f).symm⟩
  · intro e he
    obtain ⟨d,rfl⟩ : ∃ d, moveEdge σ d = e := ⟨moveEdge σ⁻¹ e, by
      simp only [← moveEdge_mul, mul_inv_cancel, moveEdge_one]⟩
    obtain ⟨r, ⟨hr,hd⟩, hu⟩ := hK.2 d ((moveEdge_valid σ).mp he)
    refine ⟨moveRound σ r, ⟨Finset.mem_image_of_mem _ hr, (moveRound_mem σ d r).mpr hd⟩, ?_⟩
    rintro t ⟨ht,het⟩
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ht
    exact congrArg (moveRound σ) (hu q ⟨hq,(moveRound_mem σ d q).mp het⟩)

section
variable {A G : Type*} [LinearOrder A] [Fintype G]
private theorem mem_orbitOf {act : G → A → A} {a b : A} :
    b ∈ orbitOf act a ↔ ∃ g, act g a = b := by
  simp [orbitOf]

private theorem fastOrbitAux_eq_filter [Group G] {act : G → A → A}
    (hone : ∀ x, act 1 x = x) (hmul : ∀ g h x, act (g * h) x = act g (act h x))
    (k : ℕ) (X : Finset A) (hsize : X.card ≤ k)
    (hstable : ∀ g x, x ∈ X → act g x ∈ X) :
    fastOrbitAux act k X = X.filter (fun x => ∀ g, x ≤ act g x) := by
  induction k generalizing X with
  | zero =>
    have he : X = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [he, fastOrbitAux]
  | succ k ih =>
    by_cases h : X.Nonempty
    · let a := X.min' h
      let Y := X \ orbitOf act a
      have ha : a ∈ X := X.min'_mem h
      have hao : a ∈ orbitOf act a := mem_orbitOf.mpr ⟨1, hone a⟩
      have hs : Y ⊂ X := Finset.ssubset_iff.mpr
        ⟨a, by simp [Y, hao], fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hy
          · exact ha
          · exact (Finset.mem_sdiff.mp hy).1⟩
      have hcard := Finset.card_lt_card hs
      have stableY (g : G) (x : A) (hx : x ∈ Y) : act g x ∈ Y := by
        obtain ⟨hxX,hxO⟩ := Finset.mem_sdiff.mp hx
        refine Finset.mem_sdiff.mpr ⟨hstable g x hxX, ?_⟩
        rintro hy
        obtain ⟨j,hj⟩ := mem_orbitOf.mp hy
        apply hxO
        refine mem_orbitOf.mpr ⟨g⁻¹ * j, ?_⟩
        rw [hmul, hj, ← hmul, inv_mul_cancel, hone]
      have hrec := ih Y (by omega) stableY
      rw [fastOrbitAux, dif_pos h]
      change insert a (fastOrbitAux act k Y) = _
      rw [hrec]
      ext x
      rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro (rfl | ⟨hx,hm⟩)
        · exact ⟨ha, fun g => X.min'_le _ (hstable g a ha)⟩
        · exact ⟨(Finset.mem_sdiff.mp hx).1, hm⟩
      · rintro ⟨hx,hm⟩
        by_cases ho : x ∈ orbitOf act a
        · obtain ⟨g,hg⟩ := mem_orbitOf.mp ho
          have hback : act g⁻¹ x = a := by
            rw [← hg, ← hmul, inv_mul_cancel, hone]
          exact Or.inl (le_antisymm ((hm g⁻¹).trans_eq hback) (X.min'_le _ hx))
        · exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨hx,ho⟩,hm⟩
    · have he := Finset.not_nonempty_iff_eq_empty.mp h
      simp [he, fastOrbitAux]

theorem fastOrbitReps_eq_filter [Group G] {act : G → A → A} {X : Finset A}
    (hone : ∀ x, act 1 x = x) (hmul : ∀ g h x, act (g * h) x = act g (act h x))
    (hstable : ∀ g x, x ∈ X → act g x ∈ X) :
    fastOrbitReps act X = X.filter (fun x => ∀ g, x ≤ act g x) :=
  fastOrbitAux_eq_filter hone hmul X.card X le_rfl hstable
end

section
variable {A G L : Type*} [Fintype G] [LinearOrder L]

/-- Retain precisely the elements with minimum key among their relabelings. -/
def orbitReps (key : A → L) (act : G → A → A) (X : Finset A) : Finset A :=
  X.filter fun x => ∀ g, key x ≤ key (act g x)
theorem mem_orbitReps {key : A → L} {act : G → A → A} {X : Finset A} {y : A} :
    y ∈ orbitReps key act X ↔ y ∈ X ∧ ∀ g, key y ≤ key (act g y) :=
  Finset.mem_filter

/-- For an injective key, every orbit in an invariant set has one representative. -/
theorem orbitReps_unique [Group G] {key : A → L} {act : G → A → A} {X : Finset A}
    (hkey : Function.Injective key) (hone : ∀ x, act 1 x = x)
    (hmul : ∀ g h x, act (g * h) x = act g (act h x))
    (hstable : ∀ g x, x ∈ X → act g x ∈ X) (x : A) (hx : x ∈ X) :
    ∃! y, y ∈ orbitReps key act X ∧ ∃ g, act g x = y := by
  classical
  let keys := Finset.univ.image (fun g : G => key (act g x))
  have hk : keys.Nonempty := ⟨key x, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, congrArg key (hone x)⟩⟩
  obtain ⟨g, _, hg⟩ := Finset.mem_image.mp (keys.min'_mem hk)
  have hmin (h : G) : key (act g x) ≤ key (act h x) := by
    rw [hg]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨h, Finset.mem_univ _, rfl⟩)
  refine ⟨act g x, ⟨mem_orbitReps.mpr ⟨hstable g x hx, ?_⟩, g, rfl⟩, ?_⟩
  · intro h
    rw [← hmul]
    exact hmin _
  · rintro _ ⟨hz, h, rfl⟩
    apply hkey
    apply le_antisymm _ (hmin h)
    have hle := (mem_orbitReps.mp hz).2 (g * h⁻¹)
    simpa only [← hmul, inv_mul_cancel_right] using hle
end

private theorem meets_pairMask {n : ℕ} (f : Fin n → Fin n) (i j : Fin n) :
    Meets (pairMask f) i j ↔ f i = f j := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [Meets, pairMask, edges, h, h.ne, min_eq_left h.le, max_eq_right h.le]
  · simp [Meets]
  · simp [Meets, pairMask, edges, h, h.ne', min_eq_right h.le, max_eq_left h.le, eq_comm]

theorem partition_round {n : ℕ} (S : Setoid (Fin n)) :
    ∃! r, r ∈ rounds n ∧ ∀ i j, Meets r i j ↔ S.r i j := by
  let f := fun i : Fin n => (Quotient.mk S i).out
  have hclass (i j : Fin n) : f i = f j ↔ S.r i j := by
    constructor
    · intro h
      apply Quotient.exact (s := S)
      simpa only [f, Quotient.out_eq] using congrArg (Quotient.mk S) h
    · intro h
      exact congrArg Quotient.out (Quotient.sound h : Quotient.mk S i = Quotient.mk S j)
  refine ⟨pairMask f, ⟨mem_rounds.mpr ⟨f,rfl⟩,fun i j => (meets_pairMask f i j).trans (hclass i j)⟩, ?_⟩
  rintro r ⟨hr,hmeet⟩
  obtain ⟨g,rfl⟩ := mem_rounds.mp hr
  ext e
  have he := (meets_pairMask g e.1 e.2).symm.trans ((hmeet e.1 e.2).trans (hclass e.1 e.2).symm)
  simp only [pairMask, Finset.mem_filter]
  exact and_congr_right (fun _ => he)

end OMA.S_mo_301381

open OMA.S_mo_301381

theorem OMA.solution : type_of% @OMA.S_mo_301381.main := by
  intro n
  let _ := LinearOrder.lift' (scheduleKey n) (scheduleKey n).injective
  have stable (σ : Equiv.Perm (Fin n)) (K : Schedule n) (hK : K ∈ labeled n) :
      relabel σ K ∈ labeled n := mem_labeled.mpr (isKlatsch_relabel σ (mem_labeled.mp hK))
  have he : generate n = orbitReps id relabel (labeled n) :=
    fastOrbitReps_eq_filter relabel_one relabel_mul stable
  refine ⟨partition_round, ?_⟩
  rw [he]
  constructor
  · intro K hK
    exact mem_labeled.mp (mem_orbitReps.mp hK).1
  · intro K hK
    exact ⟨orbitReps_unique Function.injective_id relabel_one relabel_mul stable K
      (mem_labeled.mpr hK), klatsch_card_le hK⟩
